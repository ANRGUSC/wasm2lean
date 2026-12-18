"""wasm2lean lifter: .wasm -> Lean 4 source with

  * the module bytes and the module AST as literals,
  * `decode bytes = some module`              (kernel-checked),
  * for every function a set of *node functions* over typed bit-vector
    variables (no operand stack, no locals array), each one *defined* as the
    reference semantics run from a program point, and
  * for every node a tail-form equation saying what that node computes in terms
    of bit-vector expressions, memory operations and calls to other nodes.

How an equation is certified (the modular scheme).  The code of a function is cut
into *segments*: the instructions one node runs before it jumps to another node.
For each segment the lifter emits

  1. `f.gN`    the code of the segment as a function of the code that follows it
               (`R1 R2 ... : Instrs`, the "holes");
  2. `f.nN.seg` a *segment lemma*: for every continuation `k` and every code in the
               holes, running the segment gives the tail-form summary whose leaves
               hand over to `k` or to the code in a hole.  It is closed by
               `kernel_rfl`; because `k` and the holes are variables the kernel
               stops exactly at the segment boundary;
  3. `f.nN.eq` the node equation, an *instance* of the segment lemma at the real
               continuation and the real code.  The kernel checks the instance by
               unfolding node definitions (hint `abbrev`) and comparing arguments;
               it never runs the code behind a jump.

Checking time is therefore linear in the number of instructions.

Loop headers get two equations (fuel 0 / fuel+1), so loops become recursive
functions; join points become ordinary functions (SSA blocks as functions).

This file is untrusted: every statement it prints is checked by the Lean kernel.
"""
import re, sys
from dataclasses import dataclass, field
from . import wasmparse

sys.setrecursionlimit(max(sys.getrecursionlimit(), 200000))

LEAN_TY = {'i32': 'BitVec 32', 'i64': 'BitVec 64', 'f32': 'BitVec 32', 'f64': 'BitVec 64'}
BITS = {'i32': 32, 'i64': 64, 'f32': 32, 'f64': 64}
NUMERIC = ('i32', 'i64', 'f32', 'f64')

LET_SIZE = 4         # a value written to a local/global is `let`-bound when larger than this
MAX_EXPR = 400       # cut a node when a live expression grows beyond this many nodes
MAX_INSTRS = 200     # cut a node after this many instructions
CHUNK = 48           # instructions per code definition (code that is not lifted)

# leaves of a summary are rendered twice: against an abstract continuation (segment
# lemma) and against the real nodes (node equation)
TOK_T, TOK_O, TOK_I, TOK_U = '\x01T\x02', '\x01O\x02', '\x01I\x02', '\x01U\x02'
LEAF_RE = re.compile('\x01(\\d+|[TOIU])\x02')
ABS_FIXED = {'T': '(k .trap)', 'O': '(k .oof)', 'I': '(k .invalid)', 'U': '(k .unsupported)'}
CONC_FIXED = {'T': '.trap', 'O': '.oof', 'I': '.invalid', 'U': '.unsupported'}


class Unsupported(Exception):
    pass


class E:
    """A Lean expression: `s` is self-delimited, `n` its size."""
    __slots__ = ('s', 'n')

    def __init__(self, s, n=1):
        self.s = s
        self.n = n

    def __str__(self):
        return self.s


def lit(ty, v):
    return E('%d#%d' % (v, BITS[ty]))


class CodeList:
    def __init__(self, cid, instrs):
        self.id = cid
        self.instrs = instrs
        self.spans = []       # byte span of each instruction (see wasmparse.instrs_sp)
        self.term = 0x0B      # terminator byte: `end`, or `else` for a then-branch
        self.end = 0          # position after the terminator
        self.virtual = False  # the missing else-branch of an `if` without `else`


@dataclass
class Frame:
    kind: str                 # func | block | if | loop
    base: int                 # absolute stack height where this level starts
    np: int
    nr: int
    parent: object = None
    parent_list: object = None
    parent_pos: int = 0
    nloops: int = 0           # loops enclosing this level (including itself)
    d: int = -1               # own loop index when kind == loop
    kname: str = ''           # continuation of this level (concrete)
    kaname: str = ''          # the same as a function of the parent continuation and the code after
    slot_types: list = field(default_factory=list)
    body: object = None       # loop body list
    hdr: object = None        # header node (loops)
    lp: tuple = None          # loops: (body code, np, nr, below, kseq)


@dataclass
class Node:
    name: str
    kind: str                 # plain | hdr
    L: object
    pos: int
    frame: object
    stack_types: list


class Segment:
    """what one node runs before it jumps: the unit of certification"""

    def __init__(self, node):
        self.node = node
        self.base = node.frame
        self.inline = set()       # id() of the frames entered inside this segment
        self.stops = {}           # list id -> (kind, pos): where this segment leaves the list
        self.holes = {}           # (list id, pos) -> variable for the code from there on
        self.leaves = []          # (abstract rendering, concrete rendering)


class St:
    """symbolic machine state"""

    def __init__(self, stack, locals_, mem, globals_):
        self.stack = stack        # list of (E, ty), bottom .. top
        self.locals = locals_     # list of E
        self.mem = mem            # str
        self.globals = globals_   # list of E

    def copy(self):
        return St(list(self.stack), list(self.locals), self.mem, list(self.globals))

    def maxsize(self):
        m = 1
        for e, _ in self.stack:
            if e.n > m: m = e.n
        for e in self.locals:
            if e.n > m: m = e.n
        for e in self.globals:
            if e.n > m: m = e.n
        return m


class Ctx:
    def __init__(self):
        self.fresh = 0
        self.count = 0

    def name(self, pfx):
        self.fresh += 1
        return '%s%d' % (pfx, self.fresh)


def bt_term(bt):
    if bt[0] == 'empty': return '.empty'
    if bt[0] == 'val': return '(.val .%s)' % bt[1]
    return '(.idx %d)' % bt[1]


def nat_list(xs):
    return '[' + ', '.join(str(x) for x in xs) + ']'


RUN_INSTRS = 48      # plain instructions decoded by one kernel evaluation
RUN_BYTES = 384      # ... and at most this many bytes (one longer instruction is allowed)
GROUP_ITEMS = 32     # items of a vector section decoded by one kernel evaluation
GROUP_BYTES = 512
FUNC_GROUP = 32      # functions per group of the function / code sections (kept aligned)
PAY_CHUNK = 64       # bytes per numeric literal of a byte string that is only copied
SEQUENTIAL_THRESHOLD = 8192       # above this the file is checked one declaration at a time


def hexnat(bs):
    """bytes as one little-endian numeric literal (see `unpackBytes`)"""
    bs = bytes(bs)
    return '0x' + bs[::-1].hex() if bs else '0'


def unpack(bs, rest):
    return '(unpackBytes %d %s %s)' % (len(bs), hexnat(bs), rest)


def flat_bytes(bs):
    """the file as one literal: numerals of PAY_CHUNK bytes, least significant byte first"""
    bs = bytes(bs)
    full = len(bs) // PAY_CHUNK
    tail = bs[full * PAY_CHUNK:]
    last = unpack(tail, '[]') if tail else '[]'
    if full == 0:
        return last
    xs = ',\n    '.join(hexnat(bs[i * PAY_CHUNK:(i + 1) * PAY_CHUNK]) for i in range(full))
    return 'Decode.unpackAll %d [\n    %s] %s' % (PAY_CHUNK, xs, last)


def byte_list(bs):
    """Lean term for a short byte string"""
    return nat_list(bytes(bs))


def reads(parser, bs, value):
    """a decode fact the kernel checks by running `parser` on the literal bytes"""
    return '(Decode.Reads.unpack (by intro rest; kernel_rfl) : Decode.Reads %s (unpackBytes %d %s) %d %s)' % (
        parser, len(bs), hexnat(bs), len(bs), value)


BT_FACTS = {('empty',): 'Decode.Reads.bt_empty', ('val', 'i32'): 'Decode.Reads.bt_i32',
            ('val', 'i64'): 'Decode.Reads.bt_i64', ('val', 'f32'): 'Decode.Reads.bt_f32',
            ('val', 'f64'): 'Decode.Reads.bt_f64'}


def bt_fact(bt, bs):
    if tuple(bt) in BT_FACTS:
        return BT_FACTS[tuple(bt)]
    return reads('Decode.blockType', bs, bt_term(bt))


def vt_list(ts):
    return '[' + ', '.join('.' + t for t in ts) + ']'


def tuple_ty(ts):
    return ' × '.join([LEAN_TY[t] for t in ts] + ['Unit'])


def proj(v, k, n):
    """k-th component (0-based) of a right-nested tuple variable"""
    return v + '.2' * k + '.1'


class FuncLifter:
    ENV = '(mkEnv module host fuel)'

    def __init__(self, ml, fidx):
        self.ml = ml
        self.m = ml.m
        self.fidx = fidx
        self.F = 'f%d' % fidx
        self.tidx, self.decl_locals, body = self.m.funcs[fidx - self.m.n_imported_funcs]
        self.ft = self.m.types[self.tidx]
        self.ltys = list(self.ft[0]) + list(self.decl_locals)
        self.gtys = self.m.global_types
        self.lists = {}
        self.cl = self.m.layout['codes'][fidx - self.m.n_imported_funcs]
        self.root = self.wrap(body, self.cl['spans'], 0x0B, self.cl['end'])
        self.frames = {}
        self.nodes = {}
        self.work = []
        self.consts = {}            # (list id, pos) -> Lean term of the code from there on
        self.need = set()           # code constants that some segment refers to
        self.gdefs = []             # segment code as functions of their holes
        self.kdefs = []
        self.ndefs = []
        self.lemmas = []            # segment lemmas
        self.eqs = []               # (name, params, lhs, rhs, proof)
        self.seg = None
        self.lifted = False
        self.partial = False        # reaches an instruction without semantics
        self.stats = dict(nodes=0, instrs=0)

    # ---------- code ----------
    def wrap(self, instrs, spans, term, end):
        cl = CodeList(len(self.lists), None)
        self.lists[cl.id] = cl
        cl.spans, cl.term, cl.end = spans, term, end
        out = []
        for ins, sp in zip(instrs, spans):
            if ins[0] in ('block', 'loop'):
                out.append((ins[0], ins[1], self.wrap(ins[2], sp[3], 0x0B, sp[1])))
            elif ins[0] == 'if':
                if sp[4] is None:
                    thn = self.wrap(ins[2], sp[3], 0x0B, sp[1])
                    els = self.wrap([], [], 0x0B, sp[1])
                    els.virtual = True
                else:
                    tend = (sp[3][-1][1] if sp[3] else sp[2]) + 1
                    thn = self.wrap(ins[2], sp[3], 0x05, tend)
                    els = self.wrap(ins[3], sp[4], 0x0B, sp[1])
                out.append(('if', ins[1], thn, els))
            else:
                out.append(ins)
        cl.instrs = out
        return cl

    def cname(self, L, pos):
        """name of the code constant for the suffix of list `L` from `pos`"""
        if pos >= len(L.instrs):
            return 'Instrs.nil'
        if pos == 0:
            return '%s.c%d' % (self.F, L.id)
        return '%s.c%d_%d' % (self.F, L.id, pos)

    def instr_term(self, ins):
        """a non-structured instruction"""
        op = ins[0]
        if op == 'unreachable': return '.unreachable'
        if op == 'nop': return '.nop'
        if op == 'br': return '.br %d' % ins[1]
        if op == 'br_if': return '.brIf %d' % ins[1]
        if op == 'br_table': return '.brTable %s %d' % (nat_list(ins[1]), ins[2])
        if op == 'return': return '.ret'
        if op == 'call': return '.call %d' % ins[1]
        if op == 'call_indirect': return '.callIndirect %d %d' % (ins[1], ins[2])
        if op == 'drop': return '.drop'
        if op == 'select': return '.select'
        if op == 'local.get': return '.localGet %d' % ins[1]
        if op == 'local.set': return '.localSet %d' % ins[1]
        if op == 'local.tee': return '.localTee %d' % ins[1]
        if op == 'global.get': return '.globalGet %d' % ins[1]
        if op == 'global.set': return '.globalSet %d' % ins[1]
        if op == 'load': return '.load .%s %d %d' % (ins[1], ins[2], ins[3])
        if op == 'store': return '.store .%s %d %d' % (ins[1], ins[2], ins[3])
        if op == 'memory.size': return '.memorySize'
        if op == 'memory.grow': return '.memoryGrow'
        if op == 'memory.copy': return '.memoryCopy'
        if op == 'memory.fill': return '.memoryFill'
        if op == 'i32.const': return '.i32Const %d#32' % ins[1]
        if op == 'i64.const': return '.i64Const %d#64' % ins[1]
        if op == 'f32.const': return '.f32Const %d#32' % ins[1]
        if op == 'f64.const': return '.f64Const %d#64' % ins[1]
        if op == 'iunop': return '.iunop .%s .%s' % (ins[1], ins[2])
        if op == 'ibinop': return '.ibinop .%s .%s' % (ins[1], ins[2])
        if op == 'ieqz': return '.ieqz .%s' % ins[1]
        if op == 'irelop': return '.irelop .%s .%s' % (ins[1], ins[2])
        if op == 'cvt': return '.cvt .%s' % ins[1]
        if op == 'fnum': return '.fnum %d' % ins[1]
        if op == 'other': return '.other %d %d %s' % (ins[1], ins[2], nat_list(ins[3]))
        raise Unsupported(op)

    def plain_instr(self, ins):
        """any instruction, nested code by constants (code that no segment runs)"""
        op = ins[0]
        if op in ('block', 'loop'):
            return '.%s %s %s' % (op, bt_term(ins[1]), self.plain_const(ins[2], 0))
        if op == 'if':
            return '.ite %s %s %s' % (bt_term(ins[1]), self.plain_const(ins[2], 0), self.plain_const(ins[3], 0))
        return self.instr_term(ins)

    def plain_const(self, L, pos):
        """make sure a code constant exists for the suffix of `L` from `pos` (dead code,
        functions that are not lifted); returns its name"""
        while True:
            if pos >= len(L.instrs):
                return 'Instrs.nil'
            key = (L.id, pos)
            if key in self.consts:
                return self.cname(L, pos)
            todo = []
            p = pos
            while p < len(L.instrs) and (L.id, p) not in self.consts:
                todo.append(p)
                p += CHUNK
            for q in reversed(todo):
                end = min(q + CHUNK, len(L.instrs))
                parts = [self.plain_instr(i) for i in L.instrs[q:end]]
                self.consts[(L.id, q)] = ' ;; '.join(parts + [self.cname(L, end)])
            return self.cname(L, pos)

    def code_defs(self):
        """all code definitions of the function, dependencies first"""
        for key in sorted(self.need):
            if key not in self.consts:
                self.plain_const(self.lists[key[0]], key[1])
        if (self.root.id, 0) not in self.consts:
            self.plain_const(self.root, 0)
        out = list(self.gdefs)
        byl = {}
        for (cid, pos) in self.consts:
            byl.setdefault(cid, []).append(pos)
        for cid in sorted(byl, reverse=True):
            L = self.lists[cid]
            for pos in sorted(byl[cid], reverse=True):
                out.append('def %s : Instrs := %s' % (self.cname(L, pos), self.consts[(cid, pos)]))
        return out

    def body_name(self):
        return self.cname(self.root, 0)

    # ---------- decode certificate ----------
    def dname(self, kind, L, pos):
        return '%s.%s%d%s' % (self.F, kind, L.id, '_%d' % pos if pos else '')

    def dmeasure(self):
        """fuel the decoder needs and number of bytes, for every suffix of every list"""
        self.dfuel, self.dlen = {}, {}

        def go(L):
            n = len(L.instrs)
            fu = [1] * (n + 1)
            ln = [1] * (n + 1)
            for p in range(n - 1, -1, -1):
                ins, sp = L.instrs[p], L.spans[p]
                if ins[0] in ('block', 'loop'):
                    go(ins[2])
                    fu[p] = max(self.dfuel[ins[2].id][0], fu[p + 1]) + 1
                elif ins[0] == 'if':
                    go(ins[2])
                    if sp[4] is None:
                        fu[p] = max(self.dfuel[ins[2].id][0], fu[p + 1]) + 1
                    else:
                        go(ins[3])
                        fu[p] = max(self.dfuel[ins[2].id][0], max(self.dfuel[ins[3].id][0], fu[p + 1])) + 1
                else:
                    fu[p] = fu[p + 1] + 1
                ln[p] = L.end - sp[0]
            self.dfuel[L.id], self.dlen[L.id] = fu, ln
        go(self.root)

    def dpiece(self, L, pos, top):
        """Decode fact for the suffix of `L` from `pos`, up to the next code constant.
        Returns (bytes as a function of the text of what follows, proof term)."""
        dc = self.ml.dc_term
        data = self.ml.data
        items = []
        p, n = pos, len(L.instrs)
        while True:
            if p >= n:
                term_b = (lambda rest, t=L.term: '(%d :: %s)' % (t, rest))
                term_p = '(Decode.Parses.%s %s)' % ('end_' if L.term == 0x0B else 'else_', dc)
                break
            if (p > pos or not top) and (L.id, p) in self.consts:
                term_b = (lambda rest, nm=self.dname('b', L, p): '(%s %s)' % (nm, rest))
                term_p = self.dname('p', L, p)
                break
            ins = L.instrs[p]
            if ins[0] in ('block', 'loop', 'if'):
                sp = L.spans[p]
                btb = data[sp[0] + 1:sp[2]]
                btp = bt_fact(ins[1], btb)
                b1, p1 = self.dpiece(ins[2], 0, False)
                if ins[0] == 'if' and sp[4] is not None:
                    b2, p2 = self.dpiece(ins[3], 0, False)
                    items.append((lambda rest, btb=btb, b1=b1, b2=b2: '(4 :: %s)' % unpack(btb, b1(b2(rest))),
                                  lambda sub, btp=btp, p1=p1, p2=p2: '(Decode.Parses.ite_else %s %s %s %s)' % (btp, p1, p2, sub)))
                else:
                    op, lem = {'block': (2, 'block'), 'loop': (3, 'loop'), 'if': (4, 'ite')}[ins[0]]
                    items.append((lambda rest, op=op, btb=btb, b1=b1: '(%d :: %s)' % (op, unpack(btb, b1(rest))),
                                  lambda sub, lem=lem, btp=btp, p1=p1: '(Decode.Parses.%s %s %s %s)' % (lem, btp, p1, sub)))
                p += 1
            else:
                q = p
                while q < n and q - p < RUN_INSTRS and L.instrs[q][0] not in ('block', 'loop', 'if'):
                    if q > p and ((L.id, q) in self.consts or L.spans[q][1] - L.spans[p][0] > RUN_BYTES):
                        break
                    q += 1
                bs = data[L.spans[p][0]:L.spans[q - 1][1]]
                fact = reads('(Decode.plains %s %d)' % (dc, q - p), bs,
                             '[' + ', '.join(self.instr_term(i) for i in L.instrs[p:q]) + ']')
                items.append((lambda rest, bs=bs: unpack(bs, rest),
                              lambda sub, fact=fact: '(Decode.Parses.plains %s %s)' % (fact, sub)))
                p = q

        def bfun(rest):
            t = term_b(rest)
            for wb, _ in reversed(items):
                t = wb(t)
            return t
        proof = term_p
        for _, wp in reversed(items):
            proof = wp(proof)
        return bfun, proof

    def decode_defs(self):
        """byte definitions and decode facts of the function, one per code constant, and
        the fact for its entry in the code section (`F.code`).  Call after code_defs."""
        self.dmeasure()
        dc = self.ml.dc_term
        data = self.ml.data
        out = []
        for (cid, pos) in sorted(self.consts, key=lambda k: (-k[0], -k[1])):
            L = self.lists[cid]
            bfun, proof = self.dpiece(L, pos, True)
            out.append('def %s (rest : List Nat) : List Nat := %s' % (self.dname('b', L, pos), bfun('rest')))
            out.append('theorem %s : Decode.Parses %s %d %s %d %s %d := by kernel_exact %s' % (
                self.dname('p', L, pos), dc, self.dfuel[cid][pos], self.dname('b', L, pos), self.dlen[cid][pos],
                self.cname(L, pos), L.term, proof))
        cl = self.cl
        if (self.root.id, 0) in self.consts:
            rb, rp = (lambda rest: '(%s %s)' % (self.dname('b', self.root, 0), rest)), self.dname('p', self.root, 0)
        else:
            rb, rp = self.dpiece(self.root, 0, True)
        szb, locb = data[cl['start']:cl['body']], data[cl['body']:cl['locals_end']]
        out.append('def %s.bytes (rest : List Nat) : List Nat := %s' % (self.F, unpack(szb, unpack(locb, rb('rest')))))
        decls = '[' + ', '.join('(%d, .%s)' % d for d in cl['decls']) + ']'
        out.append('theorem %s.code : Decode.Reads (Decode.code %s) %s.bytes %d (%s, %s) := by kernel_exact '
                   '(Decode.Reads.code %s %s %s (by kernel_refl) (by kernel_refl) (by kernel_refl))' % (
                       self.F, dc, self.F, cl['end'] - cl['start'], vt_list(self.decl_locals), self.body_name(),
                       reads('Decode.u32', szb, '%d' % (cl['end'] - cl['body'])),
                       reads('(Decode.vec Decode.localDecl)', locb, decls), rp))
        return out

    # ---------- parameters ----------
    def lf_params(self, n):
        return ''.join(' (lf%d : Nat)' % i for i in range(n))

    def lf_args(self, n):
        return ''.join(' lf%d' % i for i in range(n))

    def state_params(self, stack_types, lo=0):
        s = ' (mem : Mem)'
        s += ''.join(' (g%d : %s)' % (i, LEAN_TY[t]) for i, t in enumerate(self.gtys))
        s += ''.join(' (l%d : %s)' % (i, LEAN_TY[t]) for i, t in enumerate(self.ltys))
        s += ''.join(' (s%d : %s)' % (i, LEAN_TY[t]) for i, t in enumerate(stack_types) if i >= lo)
        return s

    def state_vars(self, stack_types, lo=0):
        s = ' mem'
        s += ''.join(' g%d' % i for i in range(len(self.gtys)))
        s += ''.join(' l%d' % i for i in range(len(self.ltys)))
        s += ''.join(' s%d' % i for i in range(lo, len(stack_types)))
        return s

    def fresh_state(self, stack_types):
        return St([(E('s%d' % i), t) for i, t in enumerate(stack_types)],
                  [E('l%d' % i) for i in range(len(self.ltys))], 'mem',
                  [E('g%d' % i) for i in range(len(self.gtys))])

    def state_args(self, st, stack):
        s = ' ' + st.mem
        s += ''.join(' ' + e.s for e in st.globals)
        s += ''.join(' ' + e.s for e in st.locals)
        s += ''.join(' ' + e.s for e, _ in stack)
        return s

    def vals(self, pairs):
        return '[' + ', '.join('.%s %s' % (t, e) for e, t in pairs) + ']'

    def store_term(self, mem, globs):
        return '⟨%s, %s⟩' % (mem, self.vals(list(zip(globs, self.gtys))))

    def cfg(self, st, stack):
        """configuration of one block level: `stack` is that level's operand stack, bottom first"""
        return '⟨%s, %s, %s⟩' % (self.vals(list(reversed(stack))), self.vals(list(zip(st.locals, self.ltys))),
                                 self.store_term(st.mem, st.globals))

    def config_vars(self, frame, stack_types):
        h = len(stack_types)
        stk = '[' + ', '.join('.%s s%d' % (stack_types[i], i) for i in reversed(range(frame.base, h))) + ']'
        loc = '[' + ', '.join('.%s l%d' % (t, i) for i, t in enumerate(self.ltys)) + ']'
        glb = '[' + ', '.join('.%s g%d' % (t, i) for i, t in enumerate(self.gtys)) + ']'
        return '⟨%s, %s, ⟨mem, %s⟩⟩' % (stk, loc, glb)

    def kapp(self, fr):
        """the continuation of level `fr` at a node of that level"""
        if fr.kind == 'func':
            return fr.kname
        return '(%s host fuel%s%s)' % (fr.kname, self.lf_args(fr.nloops),
                                       ''.join(' s%d' % i for i in range(fr.base)))

    # ---------- segments: holes and leaves ----------
    def hole(self, L, pos):
        """variable of the current segment lemma for the code of `L` from `pos`"""
        if pos >= len(L.instrs):
            return 'Instrs.nil'
        key = (L.id, pos)
        h = self.seg.holes.get(key)
        if h is None:
            h = 'R%d' % (len(self.seg.holes) + 1)
            self.seg.holes[key] = h
            self.need.add(key)
        return h

    def leaf(self, abstract, concrete):
        self.seg.leaves.append((abstract, concrete))
        return '\x01%d\x02' % (len(self.seg.leaves) - 1)

    def render(self, text, which):
        fixed = CONC_FIXED if which else ABS_FIXED
        leaves = self.seg.leaves

        def sub(m):
            g = m.group(1)
            if g in fixed:
                return fixed[g]
            return leaves[int(g)][which]
        # leaves do not contain tokens, one pass is enough
        return LEAF_RE.sub(sub, text)

    def depth(self, fr):
        """block levels between `fr` and the level the current segment starts in"""
        d = 0
        while fr is not self.seg.base:
            fr = fr.parent
            d += 1
        return d

    def kabs(self, fr, st):
        """continuation of level `fr` inside the current segment, over the abstract `k`"""
        if fr is self.seg.base:
            return 'k'
        P = fr.parent
        below = st.stack[P.base:fr.base]
        return '(%s host fuel %s %s%s)' % (fr.kaname, self.kabs(P, st), self.hole(fr.parent_list, fr.parent_pos + 1),
                                           ''.join(' ' + e.s for e, _ in below))

    # ---------- frames ----------
    def block_arity(self, bt):
        if bt[0] == 'empty': return 0, 0
        if bt[0] == 'val': return 0, 1
        ps, rs = self.m.types[bt[1]]
        return len(ps), len(rs)

    def enter(self, fr, L, pos, ins, st):
        key = (L.id, pos)
        if key in self.frames:
            return self.frames[key]
        kind = ins[0]
        np_, nr = self.block_arity(ins[1])
        h = len(st.stack)
        base = h - np_
        ch = Frame(kind=kind, base=base, np=np_, nr=nr, parent=fr, parent_list=L, parent_pos=pos)
        ch.slot_types = [t for _, t in st.stack[:base]]
        ch.nloops = fr.nloops + (1 if kind == 'loop' else 0)
        n = len(self.frames) + 1
        ch.kname = '%s.K%d' % (self.F, n)
        rest = self.cname(L, pos + 1)
        if pos + 1 < len(L.instrs):
            self.need.add((L.id, pos + 1))
        below = '[' + ', '.join('.%s s%d' % (ch.slot_types[i], i) for i in reversed(range(fr.base, base))) + ']'
        kp = self.kapp(fr)
        kseq = '(seqK (fun c => execK %s %s c %s) %s)' % (rest, self.ENV, kp, kp)
        params = '(host : Host) (fuel : Nat)' + self.lf_params(ch.nloops) + \
                 ''.join(' (s%d : %s)' % (i, LEAN_TY[t]) for i, t in enumerate(ch.slot_types))
        if kind == 'loop':
            ch.d = fr.nloops
            ch.body = ins[2]
            bodyc = self.cname(ins[2], 0)
            if len(ins[2].instrs) > 0:
                self.need.add((ins[2].id, 0))
            ch.lp = (bodyc, np_, nr, below, kseq)
            self.kdefs.append('defnode %s %s : Res → FRes :=\n  loopStepK (loopK (fun c kk => execK %s %s c kk) %d %d %s %s lf%d) %d %d %s %s'
                              % (ch.kname, params, bodyc, self.ENV, np_, nr, below, kseq, ch.d, np_, nr, below, kseq))
        else:
            # the continuation as a function of the parent continuation and of the code after the block
            ch.kaname = '%s.KA%d' % (self.F, n)
            slots = range(fr.base, base)
            self.kdefs.append('defnode %s (host : Host) (fuel : Nat) (k : Res → FRes) (after : Instrs)%s : Res → FRes :=\n'
                              '  blockK %d %s (seqK (fun c => execK after %s c k) k)'
                              % (ch.kaname, ''.join(' (s%d : %s)' % (i, LEAN_TY[ch.slot_types[i]]) for i in slots),
                                 nr, below, self.ENV))
            self.kdefs.append('defnode %s %s : Res → FRes :=\n  %s host fuel %s %s%s'
                              % (ch.kname, params, ch.kaname, kp, rest, ''.join(' s%d' % i for i in slots)))
        self.frames[key] = ch
        return ch

    # ---------- nodes ----------
    def node_plain(self, L, pos, fr, stack_types):
        key = ('n', L.id, pos)
        nd = self.nodes.get(key)
        if nd is None:
            nd = Node('%s.n%d' % (self.F, len(self.nodes)), 'plain', L, pos, fr, list(stack_types))
            self.nodes[key] = nd
            self.work.append(nd)
            if pos < len(L.instrs):
                self.need.add((L.id, pos))
            self.ndefs.append('defnode %s (host : Host) (fuel : Nat)%s%s : FRes :=\n  execK %s %s %s %s'
                              % (nd.name, self.lf_params(fr.nloops), self.state_params(stack_types),
                                 self.cname(L, pos), self.ENV, self.config_vars(fr, stack_types), self.kapp(fr)))
        return nd

    def jump_plain(self, L, pos, st, fr, stack):
        nd = self.node_plain(L, pos, fr, [t for _, t in stack])
        return '%s host fuel%s%s' % (nd.name, self.lf_args(fr.nloops), self.state_args(st, stack))

    def node_hdr(self, fr, stack_types):
        if fr.hdr is None:
            nd = Node('%s.n%d' % (self.F, len(self.nodes)), 'hdr', fr.body, 0, fr, list(stack_types))
            self.nodes[('h', id(fr))] = nd
            fr.hdr = nd
            self.work.append(nd)
            bodyc, np_, nr, below, kseq = fr.lp
            self.ndefs.append('defnode %s (host : Host) (fuel : Nat)%s%s : FRes :=\n  loopK (fun c kk => execK %s %s c kk) %d %d %s %s lf%d %s'
                              % (nd.name, self.lf_params(fr.nloops), self.state_params(stack_types),
                                 bodyc, self.ENV, np_, nr, below, kseq, fr.d, self.config_vars(fr, stack_types)))
        return fr.hdr

    def jump_hdr(self, fr, st, stack, lf):
        nd = self.node_hdr(fr, [t for _, t in stack])
        return '%s host fuel%s %s%s' % (nd.name, self.lf_args(fr.d), lf, self.state_args(st, stack))

    @staticmethod
    def top(st, n):
        return st.stack[len(st.stack) - n:] if n else []

    def ret(self, st):
        return '.ok %s %s' % (self.vals(self.top(st, len(self.ft[1]))), self.store_term(st.mem, st.globals))

    # ---------- leaves ----------
    def exec_abs(self, L, pos, st, fr, stack):
        """`execK` of the code of `L` from `pos` at level `fr` (the level of this segment or one
        entered inside it); `stack` is the whole operand stack"""
        return 'execK %s %s %s %s' % (self.hole(L, pos), self.ENV, self.cfg(st, stack[fr.base:]), self.kabs(fr, st))

    def cut(self, L, pos, st, fr):
        return self.leaf(self.exec_abs(L, pos, st, fr, st.stack), self.jump_plain(L, pos, st, fr, st.stack))

    def fall_end(self, fr, st):
        """the end of the instruction list of level `fr`"""
        here = self.cfg(st, st.stack[fr.base:])
        if fr.kind == 'func':
            return self.leaf('k (.ok %s)' % here, self.ret(st))
        stack = st.stack[:fr.base] + self.top(st, fr.nr)
        conc = self.jump_plain(fr.parent_list, fr.parent_pos + 1, st, fr.parent, stack)
        if id(fr) in self.seg.inline:
            return self.leaf(self.exec_abs(fr.parent_list, fr.parent_pos + 1, st, fr.parent, stack), conc)
        return self.leaf('k (.ok %s)' % here, conc)

    def branch(self, l, st, fr):
        tf = fr
        for _ in range(l):
            tf = tf.parent
        if tf.kind == 'func':
            conc = self.ret(st)
        elif tf.kind == 'loop':
            conc = self.jump_hdr(tf, st, st.stack[:tf.base] + self.top(st, tf.np), 'lf%d' % tf.d)
        else:
            stack = st.stack[:tf.base] + self.top(st, tf.nr)
            conc = self.jump_plain(tf.parent_list, tf.parent_pos + 1, st, tf.parent, stack)
        d = self.depth(fr)
        if l < d:
            # the target is a block entered inside this segment: continue after it
            stack = st.stack[:tf.base] + self.top(st, tf.nr)
            return self.leaf(self.exec_abs(tf.parent_list, tf.parent_pos + 1, st, tf.parent, stack), conc)
        return self.leaf('k (.br %d %s)' % (l - d, self.cfg(st, st.stack[fr.base:])), conc)

    def loop_entry(self, ch, L, pos, ins, st, fr):
        bodyh = self.hole(ins[2], 0)
        after = self.hole(L, pos + 1)
        kab = self.kabs(fr, st)
        below = self.vals(list(reversed(st.stack[fr.base:ch.base])))
        abstract = 'loopK (fun c kk => execK %s %s c kk) %d %d %s (seqK (fun c => execK %s %s c %s) %s) fuel %s' % (
            bodyh, self.ENV, ch.np, ch.nr, below, after, self.ENV, kab, kab, self.cfg(st, st.stack[ch.base:]))
        return self.leaf(abstract, self.jump_hdr(ch, st, st.stack, 'fuel'))

    # ---------- the code of a segment ----------
    def gen(self, L, start):
        """Lean term for the part of list `L` that the current segment covers, from `start`"""
        kind, p = self.seg.stops[L.id]
        parts = [self.instr_term(i) for i in L.instrs[start:p]]
        if kind == 'end':
            tail = 'Instrs.nil'
        elif kind == 'cut':
            tail = self.hole(L, p)
        else:
            ins = L.instrs[p]
            if kind == 'xfer':
                parts.append(self.instr_term(ins))
            elif kind == 'block':
                parts.append('.block %s (%s)' % (bt_term(ins[1]), self.gen(ins[2], 0)))
            elif kind == 'if':
                parts.append('.ite %s (%s) (%s)' % (bt_term(ins[1]), self.gen(ins[2], 0), self.gen(ins[3], 0)))
            else:
                parts.append('.loop %s %s' % (bt_term(ins[1]), self.hole(ins[2], 0)))
            tail = self.hole(L, p + 1)
        return ' ;; '.join(parts + [tail])

    # ---------- the symbolic executor ----------
    def seq(self, L, pos, st, fr, ctx):
        I = L.instrs
        seg = self.seg
        while True:
            if pos >= len(I):
                seg.stops[L.id] = ('end', pos)
                return self.fall_end(fr, st)
            if ctx.count >= MAX_INSTRS or st.maxsize() > MAX_EXPR:
                if ctx.count > 0:
                    seg.stops[L.id] = ('cut', pos)
                    return self.cut(L, pos, st, fr)
            ins = I[pos]
            op = ins[0]
            ctx.count += 1
            self.stats['instrs'] += 1
            S = st.stack
            if op == 'nop':
                pass
            elif op == 'unreachable':
                seg.stops[L.id] = ('xfer', pos)
                return TOK_T
            elif op == 'block':
                seg.stops[L.id] = ('block', pos)
                ch = self.enter(fr, L, pos, ins, st)
                seg.inline.add(id(ch))
                return self.seq(ins[2], 0, st, ch, ctx)
            elif op == 'loop':
                seg.stops[L.id] = ('loop', pos)
                ch = self.enter(fr, L, pos, ins, st)
                return self.loop_entry(ch, L, pos, ins, st, fr)
            elif op == 'if':
                seg.stops[L.id] = ('if', pos)
                c, _ = S.pop()
                ch = self.enter(fr, L, pos, ins, st)
                seg.inline.add(id(ch))
                t = self.seq(ins[2], 0, st.copy(), ch, ctx)
                e = self.seq(ins[3], 0, st.copy(), ch, ctx)
                return 'bif I32.isZero %s then (%s) else (%s)' % (c, e, t)
            elif op == 'br':
                seg.stops[L.id] = ('xfer', pos)
                return self.branch(ins[1], st, fr)
            elif op == 'br_if':
                c, _ = S.pop()
                j = self.branch(ins[1], st.copy(), fr)
                k = self.seq(L, pos + 1, st, fr, ctx)
                return 'bif I32.isZero %s then (%s) else (%s)' % (c, k, j)
            elif op == 'br_table':
                seg.stops[L.id] = ('xfer', pos)
                c, _ = S.pop()
                out = ''
                close = ''
                for j, l in enumerate(ins[1]):
                    out += 'bif I32.isIdx %s %d then (%s) else (' % (c, j, self.branch(l, st.copy(), fr))
                    close += ')'
                return out + self.branch(ins[2], st.copy(), fr) + close
            elif op == 'return':
                seg.stops[L.id] = ('xfer', pos)
                return self.leaf('k (.ret %s)' % self.cfg(st, st.stack[fr.base:]), self.ret(st))
            elif op == 'call' or op == 'call_indirect':
                if op == 'call':
                    ps, rs = self.m.func_type(ins[1])
                else:
                    ps, rs = self.m.types[ins[1]]
                    idx, _ = S.pop()
                n = len(ps)
                args = S[len(S) - n:] if n else []
                del S[len(S) - n:]
                store = self.store_term(st.mem, st.globals)
                if op == 'call_indirect':
                    callee = 'callIndirectFn %s %d ⟨%s, %s⟩ %s %s %s' % (
                        self.ENV, ins[2], vt_list(ps), vt_list(rs), idx, self.vals(args), store)
                elif ins[1] < self.m.n_imported_funcs:
                    callee = 'host %d %s %s' % (ins[1], self.vals(args), store)
                else:
                    callee = 'f%d host fuel %s%s%s' % (ins[1], st.mem, ''.join(' ' + g.s for g in st.globals),
                                                        ''.join(' ' + e.s for e, _ in args))
                r = ctx.name('r'); mv = ctx.name('mem'); gv = ctx.name('gs')
                for k, t in enumerate(rs):
                    if t not in NUMERIC: raise Unsupported('result type ' + t)
                    S.append((E(proj(r, k, len(rs))), t))
                st.mem = mv
                st.globals = [E(proj(gv, k, len(self.gtys))) for k in range(len(self.gtys))]
                rest = self.seq(L, pos + 1, st, fr, ctx)
                return 'callRetK %s %s (%s) (fun (%s : %s) (%s : Mem) (%s : %s) => %s) %s %s %s %s' % (
                    vt_list(rs), vt_list(self.gtys), callee, r, tuple_ty(rs), mv, gv, tuple_ty(self.gtys), rest,
                    TOK_T, TOK_O, TOK_I, TOK_U)
            elif op == 'drop':
                S.pop()
            elif op == 'select':
                c, _ = S.pop(); b, tb = S.pop(); a, ta = S.pop()
                S.append((E('(bif I32.isZero %s then %s else %s)' % (c, b, a), a.n + b.n + c.n + 1), ta))
            elif op == 'local.get':
                S.append((st.locals[ins[1]], self.ltys[ins[1]]))
            elif op == 'local.set':
                e = S.pop()[0]
                if e.n > LET_SIZE:
                    # name the value once: keeps the summary in SSA form and the term a DAG
                    t = ctx.name('t')
                    st.locals[ins[1]] = E(t)
                    return 'let %s := %s\n    %s' % (t, e, self.seq(L, pos + 1, st, fr, ctx))
                st.locals[ins[1]] = e
            elif op == 'local.tee':
                e, ty = S[-1]
                if e.n > LET_SIZE:
                    t = ctx.name('t')
                    S[-1] = (E(t), ty)
                    st.locals[ins[1]] = E(t)
                    return 'let %s := %s\n    %s' % (t, e, self.seq(L, pos + 1, st, fr, ctx))
                st.locals[ins[1]] = e
            elif op == 'global.get':
                S.append((st.globals[ins[1]], self.gtys[ins[1]]))
            elif op == 'global.set':
                e = S.pop()[0]
                if e.n > LET_SIZE:
                    t = ctx.name('t')
                    st.globals[ins[1]] = E(t)
                    return 'let %s := %s\n    %s' % (t, e, self.seq(L, pos + 1, st, fr, ctx))
                st.globals[ins[1]] = e
            elif op == 'load':
                a, _ = S.pop()
                fn, conv, ty = LOADS[ins[1]]
                x = ctx.name('x')
                S.append((E(conv % x if conv else x, 2 if conv else 1), ty))
                cur = st.mem
                rest = self.seq(L, pos + 1, st, fr, ctx)
                return 'optK (Mem.%s %s (BitVec.toNat %s + %d)) (fun %s => %s) %s' % (fn, cur, a, ins[3], x, rest, TOK_T)
            elif op == 'store':
                v, _ = S.pop(); a, _ = S.pop()
                fn, conv = STORES[ins[1]]
                mv = ctx.name('mem')
                old = st.mem
                st.mem = mv
                rest = self.seq(L, pos + 1, st, fr, ctx)
                return 'optK (Mem.%s %s (BitVec.toNat %s + %d) %s) (fun %s => %s) %s' % (
                    fn, old, a, ins[3], (conv % v) if conv else v, mv, rest, TOK_T)
            elif op == 'memory.size':
                S.append((E('(BitVec.ofNat 32 (Mem.pages %s))' % st.mem, 2), 'i32'))
            elif op == 'memory.grow':
                n, _ = S.pop()
                mv = ctx.name('mem'); p = ctx.name('p')
                old = st.mem
                st.mem = mv
                S.append((E(p), 'i32'))
                rest = self.seq(L, pos + 1, st, fr, ctx)
                return 'growK %s %s (fun %s %s => %s)' % (old, n, mv, p, rest)
            elif op == 'memory.copy':
                n, _ = S.pop(); s, _ = S.pop(); d, _ = S.pop()
                mv = ctx.name('mem'); old = st.mem; st.mem = mv
                rest = self.seq(L, pos + 1, st, fr, ctx)
                return 'optK (Mem.copy %s (BitVec.toNat %s) (BitVec.toNat %s) (BitVec.toNat %s)) (fun %s => %s) %s' % (
                    old, d, s, n, mv, rest, TOK_T)
            elif op == 'memory.fill':
                n, _ = S.pop(); v, _ = S.pop(); d, _ = S.pop()
                mv = ctx.name('mem'); old = st.mem; st.mem = mv
                rest = self.seq(L, pos + 1, st, fr, ctx)
                return 'optK (Mem.fill %s (BitVec.toNat %s) %s (BitVec.toNat %s)) (fun %s => %s) %s' % (
                    old, d, v, n, mv, rest, TOK_T)
            elif op in ('i32.const', 'i64.const', 'f32.const', 'f64.const'):
                ty = op[:3]
                S.append((lit(ty, ins[1]), ty))
            elif op == 'iunop':
                ns = 'I32' if ins[1] == 'w32' else 'I64'
                ty = 'i32' if ins[1] == 'w32' else 'i64'
                a, _ = S.pop()
                S.append((E('(%s.%s %s)' % (ns, ins[2], a), a.n + 1), ty))
            elif op == 'ibinop':
                ns = 'I32' if ins[1] == 'w32' else 'I64'
                ty = 'i32' if ins[1] == 'w32' else 'i64'
                b, _ = S.pop(); a, _ = S.pop()
                o = ins[2]
                if o in INFIX:
                    S.append((E('(%s %s %s)' % (a, INFIX[o], b), a.n + b.n + 1), ty))
                elif o in ('shl', 'shrS', 'shrU', 'rotl', 'rotr'):
                    S.append((E('(%s.%s %s %s)' % (ns, o, a, b), a.n + b.n + 1), ty))
                else:
                    if o == 'divS':
                        r = E('(BitVec.sdiv %s %s)' % (a, b), a.n + b.n + 1)
                    elif o == 'divU':
                        r = E('(%s / %s)' % (a, b), a.n + b.n + 1)
                    elif o == 'remS':
                        r = E('(BitVec.srem %s %s)' % (a, b), a.n + b.n + 1)
                    else:
                        r = E('(%s %% %s)' % (a, b), a.n + b.n + 1)
                    S.append((r, ty))
                    rest = self.seq(L, pos + 1, st, fr, ctx)
                    if o == 'divS':
                        return 'bif %s.isZero %s then %s else (bif %s.divSOvf %s %s then %s else (%s))' % (
                            ns, b, TOK_T, ns, a, b, TOK_T, rest)
                    return 'bif %s.isZero %s then %s else (%s)' % (ns, b, TOK_T, rest)
            elif op == 'ieqz':
                w = 32 if ins[1] == 'w32' else 64
                a, _ = S.pop()
                S.append((E('(I32.ofBool (%s == 0#%d))' % (a, w), a.n + 2), 'i32'))
            elif op == 'irelop':
                b, _ = S.pop(); a, _ = S.pop()
                S.append((E('(I32.ofBool %s)' % (RELS[ins[2]] % {'a': a, 'b': b}), a.n + b.n + 2), 'i32'))
            elif op == 'cvt':
                a, _ = S.pop()
                o = ins[1]
                if o == 'wrapI64': S.append((E('(BitVec.setWidth 32 %s)' % a, a.n + 1), 'i32'))
                elif o == 'extendI32S': S.append((E('(BitVec.signExtend 64 %s)' % a, a.n + 1), 'i64'))
                elif o == 'extendI32U': S.append((E('(BitVec.setWidth 64 %s)' % a, a.n + 1), 'i64'))
                elif o == 'i32ReinterpretF32': S.append((a, 'i32'))
                elif o == 'i64ReinterpretF64': S.append((a, 'i64'))
                elif o == 'f32ReinterpretI32': S.append((a, 'f32'))
                elif o == 'f64ReinterpretI64': S.append((a, 'f64'))
            elif op in ('fnum', 'other'):
                seg.stops[L.id] = ('xfer', pos)
                self.partial = True
                return TOK_U
            else:
                raise Unsupported(op)
            pos += 1

    # ---------- driver ----------
    def lift_node(self, nd):
        F = self.F
        fr = nd.frame
        seg = self.seg = Segment(nd)
        st = self.fresh_state(nd.stack_types)
        body = self.seq(nd.L, nd.pos, st, fr, Ctx())
        code = self.gen(nd.L, nd.pos)
        holes = list(seg.holes.items())
        if nd.pos < len(nd.L.instrs):
            gname = '%s.g%s' % (F, nd.name[len(F) + 2:])
            self.gdefs.append('def %s%s : Instrs := %s' % (gname, ''.join(' (%s : Instrs)' % h for _, h in holes), code))
            gapp = '(%s%s)' % (gname, ''.join(' ' + h for _, h in holes)) if holes else gname
            self.consts[(nd.L.id, nd.pos)] = gname + ''.join(' ' + self.cname(self.lists[c], p) for (c, p), _ in holes)
        else:
            gapp = 'Instrs.nil'
        hole_params = ''.join(' (%s : Instrs)' % h for _, h in holes)
        hole_consts = ''.join(' ' + self.cname(self.lists[c], p) for (c, p), _ in holes)
        ts = nd.stack_types
        self.lemmas.append('theorem %s.seg (host : Host) (fuel : Nat) (k : Res → FRes)%s%s :\n    execK %s %s %s k =\n    %s := by kernel_rfl'
                           % (nd.name, hole_params, self.state_params(ts, fr.base), gapp, self.ENV,
                              self.config_vars(fr, ts), self.render(body, 0)))
        conc = self.render(body, 1)
        inst = '%s.seg host fuel %s%s%s' % (nd.name, self.kapp(fr), hole_consts, self.state_vars(ts, fr.base))
        if nd.kind == 'plain':
            params = '(host : Host) (fuel : Nat)' + self.lf_params(fr.nloops) + self.state_params(ts)
            lhs = '%s host fuel%s%s' % (nd.name, self.lf_args(fr.nloops), self.state_vars(ts))
            self.eqs.append((nd.name + '.eq', params, lhs, conc, 'kernel_exact (%s)' % inst))
        else:
            bodyc, np_, nr, below, kseq = fr.lp
            outer = self.lf_params(fr.d)
            params0 = '(host : Host) (fuel : Nat)' + outer + self.state_params(ts)
            lhs0 = '%s host fuel%s 0%s' % (nd.name, self.lf_args(fr.d), self.state_vars(ts))
            self.eqs.append((nd.name + '.eq_zero', params0, lhs0, '.oof', 'kernel_rfl'))
            params = '(host : Host) (fuel : Nat)' + self.lf_params(fr.nloops) + self.state_params(ts)
            lhs = '%s host fuel%s (lf%d + 1)%s' % (nd.name, self.lf_args(fr.d), fr.d, self.state_vars(ts))
            cfgv = self.config_vars(fr, ts)
            step = 'loopK_succ (fun c kk => execK %s %s c kk) %d %d %s %s lf%d %s' % (
                bodyc, self.ENV, np_, nr, below, kseq, fr.d, cfgv)
            mid = 'execK %s %s %s %s' % (bodyc, self.ENV, cfgv, self.kapp(fr))
            self.eqs.append((nd.name + '.eq_succ', params, lhs, conc,
                             'kernel_trans (%s) via (%s) with (%s)' % (step, mid, inst)))

    def lift(self):
        for t in self.ltys + list(self.ft[1]):
            if t not in NUMERIC:
                raise Unsupported('type ' + t)
        F = self.F
        top = Frame(kind='func', base=0, np=0, nr=len(self.ft[1]), kname='%s.K0' % F)
        self.kdefs.append('defnode %s.K0 : Res → FRes := finishK %d' % (F, len(self.ft[1])))
        n0 = self.node_plain(self.root, 0, top, [])
        nargs = len(self.ft[0])
        ev = self.ml.entry_vars(self.fidx)
        zeros = ''.join(' %s' % lit(t, 0) for t in self.decl_locals)
        args = '[' + ', '.join('.%s a%d' % (t, i) for i, t in enumerate(self.ft[0])) + ']'
        glob = '[' + ', '.join('.%s g%d' % (t, i) for i, t in enumerate(self.gtys)) + ']'
        self.eqs.append(('%s.eq_zero' % F, self.ml.entry_params(self.fidx, fuel=False),
                         '%s host 0%s' % (F, ev), '.oof', 'kernel_rfl'))
        self.eqs.append(('%s.eq_succ' % F, self.ml.entry_params(self.fidx, fuel=True),
                         '%s host (fuel + 1)%s' % (F, ev), '%s host fuel%s%s' % (n0.name, ev, zeros),
                         'kernel_exact (invoke_succ host fuel module %d %s ⟨mem, %s⟩ ⟨%d, %s, %s⟩ (by kernel_rfl) (by kernel_rfl))'
                         % (self.fidx, args, glob, self.tidx, vt_list(self.decl_locals), self.body_name())))
        while self.work:
            self.lift_node(self.work.pop(0))
        self.stats['nodes'] = len(self.nodes)
        self.lifted = True


INFIX = {'add': '+', 'sub': '-', 'mul': '*', 'and': '&&&', 'or': '|||', 'xor': '^^^'}
RELS = {'eq': '(%(a)s == %(b)s)', 'ne': '(%(a)s != %(b)s)',
        'ltS': '(BitVec.slt %(a)s %(b)s)', 'ltU': '(BitVec.ult %(a)s %(b)s)',
        'gtS': '(BitVec.slt %(b)s %(a)s)', 'gtU': '(BitVec.ult %(b)s %(a)s)',
        'leS': '(BitVec.sle %(a)s %(b)s)', 'leU': '(BitVec.ule %(a)s %(b)s)',
        'geS': '(BitVec.sle %(b)s %(a)s)', 'geU': '(BitVec.ule %(b)s %(a)s)'}
LOADS = {'i32': ('load32', None, 'i32'), 'i64': ('load64', None, 'i64'),
         'f32': ('load32', None, 'f32'), 'f64': ('load64', None, 'f64'),
         'i32_8s': ('load8', '(BitVec.signExtend 32 %s)', 'i32'), 'i32_8u': ('load8', '(BitVec.setWidth 32 %s)', 'i32'),
         'i32_16s': ('load16', '(BitVec.signExtend 32 %s)', 'i32'), 'i32_16u': ('load16', '(BitVec.setWidth 32 %s)', 'i32'),
         'i64_8s': ('load8', '(BitVec.signExtend 64 %s)', 'i64'), 'i64_8u': ('load8', '(BitVec.setWidth 64 %s)', 'i64'),
         'i64_16s': ('load16', '(BitVec.signExtend 64 %s)', 'i64'), 'i64_16u': ('load16', '(BitVec.setWidth 64 %s)', 'i64'),
         'i64_32s': ('load32', '(BitVec.signExtend 64 %s)', 'i64'), 'i64_32u': ('load32', '(BitVec.setWidth 64 %s)', 'i64')}
STORES = {'i32': ('store32', None), 'i64': ('store64', None), 'f32': ('store32', None), 'f64': ('store64', None),
          'i32_8': ('store8', '(BitVec.setWidth 8 %s)'), 'i32_16': ('store16', '(BitVec.setWidth 16 %s)'),
          'i64_8': ('store8', '(BitVec.setWidth 8 %s)'), 'i64_16': ('store16', '(BitVec.setWidth 16 %s)'),
          'i64_32': ('store32', '(BitVec.setWidth 32 %s)')}


SEC_FIELD = {1: 'types', 2: 'imports', 3: 'funcTys', 4: 'tables', 5: 'mems', 6: 'globals', 7: 'exports',
             8: 'start', 9: 'elems', 10: 'codes', 11: 'datas', 12: 'dataCount'}
SEC_LEMMA = {1: 'types', 2: 'imports', 3: 'funcTys', 4: 'tables', 5: 'mems', 6: 'globals', 7: 'exports',
             8: 'start', 9: 'elems', 10: 'codes', 11: 'datas', 12: 'dataCount'}
SEC_PARSER = {1: ('Decode.funcType', 'FuncType'), 2: ('Decode.«import»', 'Import'), 3: ('Decode.u32', 'Nat'),
              4: ('Decode.table', 'Table'), 5: ('Decode.limits', 'Limits'), 6: ('Decode.global', 'Global'),
              7: ('Decode.«export»', 'Export'), 9: ('Decode.elem', 'Elem'),
              10: (None, 'List ValType × Instrs'), 11: ('Decode.data', 'Data')}
LIST_NAMES = [('types', 'FuncType'), ('imports', 'Import'), ('funcTys', 'Nat'), ('tables', 'Table'),
              ('mems', 'Limits'), ('globals', 'Global'), ('exports', 'Export'), ('elems', 'Elem'),
              ('codes', 'List ValType × Instrs'), ('datas', 'Data')]


class ModuleLifter:
    """Lifts one module.  The output has three kinds of parts, which `lift` joins into
    one file and `lift_files` writes as several files that are checked in parallel:

      code parts    per function: its code (constants and segment code), the bytes it
                    is decoded from, and the decode facts for them;
      module part   the module literal, the decode facts of the sections, and
                    `decode_eq : decode bytes = some module`;
      function parts  per function: node functions, segment lemmas, equations.

    The decode certificate is assembled from one small kernel-checked fact per run of
    instructions, per function and per section (see lean/Wasm2Lean/Cert.lean), so it is
    checked by the kernel alone at any module size, in time linear in the file size.
    `bytes` is the file as one literal; `bytes_eq` shows it equal to the byte list the
    facts are about."""

    def __init__(self, data: bytes, name: str, strip_custom=False):
        """The certificate `decode bytes = some module` is about `self.data`: the file,
        or (strip_custom=True) the file with its custom sections removed."""
        self.orig = data
        self.stripped = bool(strip_custom)
        self.data = wasmparse.strip_custom(data) if self.stripped else data
        self.m = wasmparse.parse(self.data)
        self.name = name
        self.dc_term = 'false' if self.m.data_count is None else 'true'
        self.gtys = self.m.global_types
        for t in self.gtys:
            if t not in NUMERIC:
                raise Unsupported('global type ' + t)
        self.report = {}

    def entry_params(self, f, fuel):
        ps, _ = self.m.func_type(f)
        s = '(host : Host)' + (' (fuel : Nat)' if fuel else '') + ' (mem : Mem)'
        s += ''.join(' (g%d : %s)' % (i, LEAN_TY[t]) for i, t in enumerate(self.gtys))
        s += ''.join(' (a%d : %s)' % (i, LEAN_TY[t]) for i, t in enumerate(ps))
        return s

    def entry_vars(self, f):
        ps, _ = self.m.func_type(f)
        return ' mem' + ''.join(' g%d' % i for i in range(len(self.gtys))) + ''.join(' a%d' % i for i in range(len(ps)))

    # ---------- module literal ----------
    def const_expr(self, instrs):
        return ' ;; '.join([self.anyfl.instr_term(i) for i in instrs] + ['Instrs.nil'])

    def seg_mode(self, mode):
        if mode[0] == 'active':
            return '(.active %d (%s))' % (mode[1], self.const_expr(mode[2]))
        return '.' + mode[0]

    @staticmethod
    def lim(l):
        return '⟨%d, %s⟩' % (l[0], 'none' if l[1] is None else 'some %d' % l[1])

    def item_terms(self, sid):
        """Lean terms of the items of a vector section"""
        m = self.m
        lim = self.lim
        if sid == 1:
            return ['⟨%s, %s⟩' % (vt_list(p), vt_list(r)) for p, r in m.types]
        if sid == 2:
            def desc(d):
                if d[0] == 'func': return '.func %d' % d[1]
                if d[0] == 'table': return '.table .%s %s' % (d[1], lim(d[2]))
                if d[0] == 'mem': return '.mem %s' % lim(d[1])
                return '.global .%s %s' % (d[1], 'true' if d[2] else 'false')
            return ['⟨%s, %s, %s⟩' % (nat_list(a), nat_list(b), desc(d)) for a, b, d in m.imports]
        if sid == 3:
            return ['%d' % t for t, _, _ in m.funcs]
        if sid == 4:
            return ['⟨.%s, %s⟩' % (rt, lim(l)) for rt, l in m.tables]
        if sid == 5:
            return [lim(l) for l in m.mems]
        if sid == 6:
            return ['⟨.%s, %s, %s⟩' % (t, 'true' if mu else 'false', self.const_expr(init)) for t, mu, init in m.globals]
        if sid == 7:
            return ['⟨%s, %d, %d⟩' % (nat_list(n), k, i) for n, k, i in m.exports]
        if sid == 9:
            return ['⟨%s, [%s]⟩' % (self.seg_mode(mode), ', '.join('none' if f is None else 'some %d' % f for f in fs))
                    for mode, fs in m.elems]
        raise KeyError(sid)

    # ---------- decode certificate: building blocks ----------
    def payload(self, out, name, bs, size_text=None):
        """`def name (rest)`: the bytes `bs` in front of `rest`, never unpacked by the
        decode certificate; `theorem name.ch : Decode.Chunk name <size>`"""
        bs = bytes(bs)
        n = len(bs)
        size_text = size_text or '%d' % n
        full = n // PAY_CHUNK
        tail = bs[full * PAY_CHUNK:]
        if n == 0:
            out.append('def %s (rest : List Nat) : List Nat := rest' % name)
            proof = 'Decode.Chunk.id'
        elif full == 0:
            out.append('def %s.x : Nat := %s' % (name, hexnat(bs)))
            out.append('def %s (rest : List Nat) : List Nat := unpackBytes %d %s.x rest' % (name, n, name))
            proof = '(Decode.Chunk.unpack %d %s.x)' % (n, name)
        else:
            out.append('def %s.xs : List Nat := [\n    %s]' % (
                name, ',\n    '.join(hexnat(bs[i * PAY_CHUNK:(i + 1) * PAY_CHUNK]) for i in range(full))))
            if tail:
                out.append('def %s.x : Nat := %s' % (name, hexnat(tail)))
                out.append('def %s (rest : List Nat) : List Nat := Decode.unpackAll %d %s.xs (unpackBytes %d %s.x rest)'
                           % (name, PAY_CHUNK, name, len(tail), name))
                proof = '(Decode.Chunk.comp (Decode.Chunk.unpackAll %d %s.xs) (Decode.Chunk.unpack %d %s.x))' % (
                    PAY_CHUNK, name, len(tail), name)
            else:
                out.append('def %s (rest : List Nat) : List Nat := Decode.unpackAll %d %s.xs rest' % (name, PAY_CHUNK, name))
                proof = '(Decode.Chunk.unpackAll %d %s.xs)' % (PAY_CHUNK, name)
        out.append('theorem %s.ch : Decode.Chunk %s %s := by kernel_exact %s' % (name, name, size_text, proof))

    def const_expr_fact(self, a, b, instrs):
        """Parses fact for a constant expression at bytes [a, b): (bytes fn, proof, fuel, length)"""
        for ins in instrs:
            if ins[0] in ('block', 'loop', 'if'):
                raise Unsupported('structured instruction in a constant expression')
        data = self.data
        if not instrs:
            return (lambda rest: '(11 :: %s)' % rest), '(Decode.Parses.end_ true)'
        bs = data[a:b - 1]
        fact = reads('(Decode.plains true %d)' % len(instrs), bs,
                     '[' + ', '.join(self.anyfl.instr_term(i) for i in instrs) + ']')
        return (lambda rest: unpack(bs, '(11 :: %s)' % rest)), '(Decode.Parses.plains %s (Decode.Parses.end_ true))' % fact

    def vec_cert(self, out, pfx, lname, lty, parser, c0, c1, count, items, group=None):
        """Decode fact for a vector: count at bytes [c0, c1), then `items`, each
        ('eval', a, b, term) — decoded by kernel evaluation, in groups — or
        ('fact', bytes fn, length, term, fact) — decoded by an earlier fact.
        Emits the list `lname` (in groups `lname.l<j>` and tails `lname.tl<j>` when it
        is long), `def pfx.b`, and `theorem pfx.r : Reads (vec parser) pfx.b <len> lname`.
        Returns (length, number of groups)."""
        data = self.data
        groups = []
        cur = None
        for it in items:
            if group is not None:
                fits = cur is not None and cur[0] == it[0] and len(cur[1]) < group
            elif it[0] == 'eval':
                fits = (cur is not None and cur[0] == 'eval' and len(cur[1]) < GROUP_ITEMS
                        and it[2] - cur[1][0][1] <= GROUP_BYTES)
            else:
                fits = cur is not None and cur[0] == 'fact' and len(cur[1]) < GROUP_ITEMS
            if not fits:
                cur = (it[0], [])
                groups.append(cur)
            cur[1].append(it)
        cb = data[c0:c1]
        if len(groups) <= 1 and (not groups or groups[0][0] == 'eval'):
            its = groups[0][1] if groups else []
            end = its[-1][2] if its else c1
            bs = data[c0:end]
            out.append('def %s : List (%s) := [%s]' % (lname, lty, ', '.join(it[3] for it in its)))
            out.append('def %s.b (rest : List Nat) : List Nat := %s' % (pfx, unpack(bs, 'rest')))
            out.append('theorem %s.r : Decode.Reads (Decode.vec %s) %s.b %d %s := by kernel_exact %s' % (
                pfx, parser, pfx, len(bs), lname, reads('(Decode.vec %s)' % parser, bs, lname)))
            return len(bs), 1
        m = len(groups)
        gbytes, glen, gcount = [], [], []
        for j, (kind, its) in enumerate(groups):
            lj = '%s.l%d' % (lname, j)
            out.append('def %s : List (%s) := [%s]' % (lj, lty, ', '.join(it[3] for it in its)))
            if kind == 'eval':
                bs = data[its[0][1]:its[-1][2]]
                out.append('theorem %s.g%d : Decode.Reads (Decode.vecN %s %d) (unpackBytes %d %s) %d %s := Decode.Reads.unpack (by intro rest; kernel_rfl)'
                           % (pfx, j, parser, len(its), len(bs), hexnat(bs), len(bs), lj))
                gbytes.append(lambda rest, bs=bs: unpack(bs, rest))
                glen.append(len(bs))
            else:
                def gb(rest, its=its):
                    t = rest
                    for it in reversed(its):
                        t = '(%s %s)' % (it[1], t)
                    return t
                proof = '(Decode.Reads.vecN_one %s)' % its[-1][4]
                for it in reversed(its[:-1]):
                    proof = '(Decode.Reads.vecN_cons %s %s)' % (it[4], proof)
                n = sum(it[2] for it in its)
                out.append('def %s.gb%d (rest : List Nat) : List Nat := %s' % (pfx, j, gb('rest')))
                out.append('theorem %s.g%d : Decode.Reads (Decode.vecN %s %d) %s.gb%d %d %s := by kernel_exact %s'
                           % (pfx, j, parser, len(its), pfx, j, n, lj, proof))
                gbytes.append(lambda rest, nm='%s.gb%d' % (pfx, j): '(%s %s)' % (nm, rest))
                glen.append(n)
            gcount.append(len(its))
        cnt = tot = 0
        for j in range(m - 1, -1, -1):
            cnt += gcount[j]
            tot += glen[j]
            tl = lname if j == 0 else '%s.tl%d' % (lname, j)
            if j == m - 1:
                out.append('def %s : List (%s) := %s.l%d' % (tl, lty, lname, j))
                out.append('def %s.tb%d (rest : List Nat) : List Nat := %s' % (pfx, j, gbytes[j]('rest')))
                proof = '%s.g%d' % (pfx, j)
            else:
                out.append('def %s : List (%s) := %s.l%d ++ %s.tl%d' % (tl, lty, lname, j, lname, j + 1))
                out.append('def %s.tb%d (rest : List Nat) : List Nat := %s' % (
                    pfx, j, gbytes[j]('(%s.tb%d rest)' % (pfx, j + 1))))
                proof = '(Decode.Reads.vecN_append %s.g%d %s.t%d)' % (pfx, j, pfx, j + 1)
            out.append('theorem %s.t%d : Decode.Reads (Decode.vecN %s %d) %s.tb%d %d %s := by kernel_exact %s'
                       % (pfx, j, parser, cnt, pfx, j, tot, tl, proof))
        out.append('def %s.b (rest : List Nat) : List Nat := %s' % (pfx, unpack(cb, '(%s.tb0 rest)' % pfx)))
        out.append('theorem %s.r : Decode.Reads (Decode.vec %s) %s.b %d %s := by kernel_exact (Decode.Reads.vec %s %s.t0)'
                   % (pfx, parser, pfx, len(cb) + tot, lname, reads('Decode.u32', cb, '%d' % count), pfx))
        return len(cb) + tot, m

    def section_cert(self, out, sec):
        """decode fact `sec<id>.r` for the body of a non-custom section"""
        sid = sec['id']
        data = self.data
        m = self.m
        pfx = 'sec%d' % sid
        if sid in (8, 12):
            bs = data[sec['body']:sec['end']]
            out.append('def %s.b (rest : List Nat) : List Nat := %s' % (pfx, unpack(bs, 'rest')))
            out.append('theorem %s.r : Decode.Reads Decode.u32 %s.b %d %d := by kernel_exact %s' % (
                pfx, pfx, len(bs), m.start if sid == 8 else m.data_count,
                reads('Decode.u32', bs, '%d' % (m.start if sid == 8 else m.data_count))))
            return
        parser, lty = SEC_PARSER[sid]
        lname = SEC_FIELD[sid]
        spans = sec['items']
        group = None
        if sid == 10:
            parser = '(Decode.code %s)' % self.dc_term
            nimp = m.n_imported_funcs
            items = []
            for i, (a, b) in enumerate(spans):
                fl = self.lifters[i + nimp]
                items.append(('fact', '%s.bytes' % fl.F, b - a,
                              '(%s, %s)' % (vt_list(fl.decl_locals), fl.body_name()), '%s.code' % fl.F))
            group = FUNC_GROUP
        elif sid == 11:
            items = []
            for i, ((a, b), (mode, payload), di) in enumerate(zip(spans, m.datas, sec['data'])):
                d = 'd%d' % i
                self.payload(out, d + '.pay', payload)
                flag = data[a:di['flag_end']]
                lenb = data[di['expr_end']:di['len_end']]
                bv = '(Decode.Reads.bytesVec %s %s.pay.ch)' % (reads('Decode.u32', lenb, '%d' % len(payload)), d)
                tail = unpack(lenb, '(%s.pay rest)' % d)
                if di['flag'] == 1:
                    bfn = unpack(flag, tail)
                    proof = '(Decode.Reads.data_passive %s %s)' % (reads('Decode.u32', flag, '1'), bv)
                else:
                    eb, ep = self.const_expr_fact(di['mi_end'], di['expr_end'], mode[2])
                    if di['flag'] == 0:
                        bfn = unpack(flag, eb(tail))
                        proof = '(Decode.Reads.data_active0 %s %s (by kernel_refl) %s)' % (reads('Decode.u32', flag, '0'), ep, bv)
                    else:
                        mib = data[di['flag_end']:di['mi_end']]
                        bfn = unpack(flag, unpack(mib, eb(tail)))
                        proof = '(Decode.Reads.data_active %s %s %s (by kernel_refl) %s)' % (
                            reads('Decode.u32', flag, '2'), reads('Decode.u32', mib, '%d' % mode[1]), ep, bv)
                term = '⟨%s, %s.pay []⟩' % (self.seg_mode(mode), d)
                out.append('def %s.b (rest : List Nat) : List Nat := %s' % (d, bfn))
                out.append('theorem %s.r : Decode.Reads Decode.data %s.b %d %s := by kernel_exact %s' % (d, d, b - a, term, proof))
                items.append(('fact', d + '.b', b - a, term, d + '.r'))
        elif sid == 9:
            terms = self.item_terms(9)
            items = []
            for i, ((a, b), (mode, fs), ei) in enumerate(zip(spans, m.elems, sec['elem'])):
                if ei is None or (len(fs) <= GROUP_ITEMS and b - a <= GROUP_BYTES):
                    items.append(('eval', a, b, terms[i]))
                    continue
                e = 'e%d' % i
                r = wasmparse.R(data, ei['count_end'], b)
                sub = []
                for f in fs:
                    p0 = r.p
                    r.u()
                    sub.append(('eval', p0, r.p, 'some %d' % f))
                vlen, _ = self.vec_cert(out, e + '.v', e + '.fs', 'Option Nat', 'Decode.funcIdxOpt',
                                        ei['expr_end'], ei['count_end'], len(fs), sub)
                flag = data[a:ei['flag_end']]
                eb, ep = self.const_expr_fact(ei['flag_end'], ei['expr_end'], mode[2])
                term = '⟨%s, %s.fs⟩' % (self.seg_mode(mode), e)
                out.append('def %s.b (rest : List Nat) : List Nat := %s' % (e, unpack(flag, eb('(%s.v.b rest)' % e))))
                out.append('theorem %s.r : Decode.Reads Decode.elem %s.b %d %s := by kernel_exact '
                           '(Decode.Reads.elem0 %s %s (by kernel_refl) %s.v.r)' % (
                               e, e, b - a, term, reads('Decode.u32', flag, '0'), ep, e))
                items.append(('fact', e + '.b', b - a, term, e + '.r'))
        else:
            terms = self.item_terms(sid)
            items = [('eval', a, b, t) for (a, b), t in zip(spans, terms)]
            if sid == 3:
                group = FUNC_GROUP
        _, ng = self.vec_cert(out, pfx, lname, lty, parser, sec['body'], sec['count_end'], len(spans), items, group)
        self.ngroups[sid] = ng

    def module_part(self):
        """module literal and its decode certificate"""
        m = self.m
        data = self.data
        out = []
        secs = m.layout['sections']
        self.ngroups = {}
        present = set(s['id'] for s in secs)
        nc = 0
        for sec in secs:
            if sec['id'] == 0:
                sec['cs'] = 'cs%d' % nc
                nc += 1
                self.payload(out, sec['cs'] + '.pay', data[sec['name_end']:sec['end']],
                             '(%d - %d)' % (sec['end'] - sec['body'], sec['name_end'] - sec['body']))
            else:
                self.section_cert(out, sec)
        for sid, (lname, lty) in zip((1, 2, 3, 4, 5, 6, 7, 9, 10, 11), LIST_NAMES):
            if sid not in present:
                out.append('def %s : List (%s) := []' % (lname, lty))
        # functions = function section zipped with code section
        nimp = m.n_imported_funcs
        fterms = ['⟨%d, %s, %s⟩' % (t, vt_list(ls), self.lifters[i + nimp].body_name())
                  for i, (t, ls, _) in enumerate(m.funcs)]
        ng = self.ngroups.get(3, 1)
        if ng <= 1:
            out.append('def funcs : List Func := [%s]' % ',\n    '.join(fterms))
            out.append('theorem zip : Decode.zipFuncs funcTys codes = some funcs := by kernel_rfl')
        else:
            for j in range(ng - 1, -1, -1):
                out.append('def funcs.l%d : List Func := [%s]' % (j, ',\n    '.join(fterms[j * FUNC_GROUP:(j + 1) * FUNC_GROUP])))
                out.append('theorem zip.g%d : Decode.zipFuncs funcTys.l%d codes.l%d = some funcs.l%d := by kernel_rfl' % (j, j, j, j))
                nm = (lambda base, j=j: base if j == 0 else '%s.tl%d' % (base, j))
                if j == ng - 1:
                    out.append('def %s : List Func := funcs.l%d' % (nm('funcs'), j))
                    proof = 'zip.g%d' % j
                else:
                    out.append('def %s : List Func := funcs.l%d ++ funcs.tl%d' % (nm('funcs'), j, j + 1))
                    proof = '(Decode.zipFuncs_append zip.g%d zip.t%d)' % (j, j + 1)
                out.append('theorem %s : Decode.zipFuncs %s %s = some %s := by kernel_exact %s' % (
                    'zip' if j == 0 else 'zip.t%d' % j, nm('funcTys'), nm('codes'), nm('funcs'), proof))
        out.append('\ndef module : Module :=\n  { types := types, imports := imports, funcs := funcs, tables := tables, mems := mems,\n'
                   '    globals := globals, exports := exports, start := %s, elems := elems, datas := datas,\n'
                   '    dataCount := %s }\n' % ('none' if m.start is None else 'some %d' % m.start,
                                               'none' if m.data_count is None else 'some %d' % m.data_count))
        # the sections, last to first
        out.append('def raw0 : Decode.Raw := {}')
        nraw = 0
        for sec in secs:
            sec['raw_in'] = nraw
            if sec['id'] != 0:
                nraw += 1
                fld = SEC_FIELD[sec['id']]
                val = fld if sec['id'] not in (8, 12) else 'some %d' % (m.start if sec['id'] == 8 else m.data_count)
                out.append('def raw%d : Decode.Raw := { raw%d with %s := %s }' % (nraw, nraw - 1, fld, val))
        n = len(secs)
        prev = '0'
        for sec in secs:
            sec['prev'] = prev
            if sec['id'] != 0:
                prev = '(Decode.sectionRank %d)' % sec['id']
        last_prev = prev
        for j in range(n - 1, -1, -1):
            sec = secs[j]
            sid = sec['id']
            szb = data[sec['start'] + 1:sec['body']]
            size = sec['end'] - sec['body']
            nxt = 'tail%d' % (j + 1) if j + 1 < n else '[]'
            fuel = 1000000 - j
            if j + 1 < n:
                hn = 'chain%d' % (j + 1)
            else:
                hn = '(Decode.sections_nil %d %s raw%d)' % (fuel - 2, last_prev, nraw)
            hu = reads('Decode.u32', szb, '%d' % size)
            if sid == 0:
                nmb = data[sec['body']:sec['name_end']]
                nm = nat_list(sec['name'])
                used = sec['name_end'] - sec['body']
                out.append('def tail%d : List Nat := 0 :: %s' % (j, unpack(szb, unpack(nmb, '(%s.pay %s)' % (sec['cs'], nxt)))))
                proof = ('(Decode.sections_custom (f := %d) (prev := %s) (raw := raw%d) (rest := %s) %s %s '
                         '(by intro r; kernel_rfl : ∀ r : List Nat, Decode.lebSize 5 (unpackBytes %d %s r) + (%s : List Nat).length = %d) '
                         '(by kernel_refl) %s.pay.ch %s)') % (
                             fuel - 1, sec['prev'], sec['raw_in'], nxt, hu, reads('Decode.name', nmb, nm),
                             len(nmb), hexnat(nmb), nm, used, sec['cs'], hn)
            else:
                out.append('def tail%d : List Nat := %d :: %s' % (j, sid, unpack(szb, '(sec%d.b %s)' % (sid, nxt))))
                if sid == 10:
                    hb = '(Decode.sectionBody_codes (raw := raw%d) %s (by kernel_rfl) sec10.r)' % (sec['raw_in'], self.dc_term)
                else:
                    hb = '(Decode.sectionBody_%s (raw := raw%d) sec%d.r)' % (SEC_LEMMA[sid], sec['raw_in'], sid)
                proof = ('(Decode.sections_sec (f := %d) (prev := %s) (id := %d) (raw := raw%d) (raw\' := raw%d) (rest := %s) '
                         '(by kernel_refl) (by kernel_refl) %s sec%d.r.1 %s %s)') % (
                             fuel - 1, sec['prev'], sid, sec['raw_in'], sec['raw_in'] + 1, nxt, hu, sid, hb, hn)
            out.append('theorem chain%d : Decode.sections %d %s tail%d raw%d = some raw%d := by kernel_exact %s' % (
                j, fuel, sec['prev'], j, sec['raw_in'], nraw, proof))
        if n == 0:
            out.append('def tail0 : List Nat := []')
            out.append('theorem chain0 : Decode.sections 1000000 0 tail0 raw0 = some raw0 := by kernel_exact (Decode.sections_nil 999999 0 raw0)')
        out.append('\n/-- the bytes of the module as the decode facts see them: one chunk per function, per')
        out.append('    group of section items and per byte string that is only copied -/')
        out.append('def sbytes : List Nat := 0 :: 97 :: 115 :: 109 :: 1 :: 0 :: 0 :: 0 :: tail0')
        out.append('theorem decode_s : decode sbytes = some module := by kernel_exact (decode_of chain0 zip (by kernel_refl))')
        return out

    def cert_part(self):
        out = []
        out.append('/-- The file, byte for byte (numeric literals of %d bytes, least significant byte first). -/' % PAY_CHUNK)
        out.append('def bytes : List Nat := %s' % flat_bytes(self.data))
        out.append('theorem bytes_eq : bytes = sbytes := Decode.bytesEq_sound (by kernel_rfl)')
        out.append('/-- The module literal is exactly what the decoder reads from the bytes. -/')
        out.append('theorem decode_eq : decode bytes = some module := (congrArg decode bytes_eq).trans decode_s\n')
        return out

    def entries(self):
        m = self.m
        out = []
        nimp = m.n_imported_funcs
        for f in range(nimp + len(m.funcs)):
            ps, rs = m.func_type(f)
            if not all(t in NUMERIC for t in list(ps) + list(rs)):
                continue
            nm = m.func_names.get(f)
            if nm:
                out.append('/-- wasm function %d: `%s` -/' % (f, nm.replace('-/', '- /')))
            out.append('def f%d %s : FRes :=\n  invoke host fuel module %d %s ⟨mem, %s⟩' % (
                f, self.entry_params(f, True), f,
                '[' + ', '.join('.%s a%d' % (t, i) for i, t in enumerate(ps)) + ']',
                '[' + ', '.join('.%s g%d' % (t, i) for i, t in enumerate(self.gtys)) + ']'))
        out.append('')
        return out

    HEADER = ['import Wasm2Lean', 'open Wasm2Lean', 'set_option maxRecDepth 1000000', 'set_option maxHeartbeats 0',
              'set_option linter.unusedVariables false', 'set_option autoImplicit false']

    def build(self, only=None):
        """lift everything; fills self.parts and self.report"""
        import hashlib
        m = self.m
        nimp = m.n_imported_funcs
        lifters = self.lifters = {}
        skipped = {}
        todo = []
        for i in range(len(m.funcs)):
            f = i + nimp
            fl = FuncLifter(self, f)
            if only is None or f in only:
                try:
                    fl.lift()
                    todo.append(f)
                except Unsupported as e:
                    skipped[f] = str(e)
                    fl = FuncLifter(self, f)     # code only
            lifters[f] = fl
        self.anyfl = next(iter(lifters.values())) if lifters else FuncLifter.__new__(FuncLifter)
        code = {}
        for f, fl in lifters.items():
            code[f] = ['/-! ### function %d %s: code and its decoding -/' % (f, m.func_names.get(f, ''))] \
                + fl.code_defs() + fl.decode_defs() + ['']
        fn = {}
        neq = 0
        for f in todo:
            fl = lifters[f]
            o = ['/-! ### function %d %s -/' % (f, m.func_names.get(f, ''))]
            o.extend(fl.kdefs)
            o.extend(fl.ndefs)
            o.extend(fl.lemmas)
            for nm, params, lhs, rhs, proof in fl.eqs:
                o.append('theorem %s %s :\n    %s =\n    %s := by %s' % (nm, params, lhs, rhs, proof))
                neq += 1
            o.append('')
            fn[f] = o
        self.parts = dict(
            banner=['/- generated by wasm2lean — do not edit',
                    '   source file : %d bytes, sha256 %s' % (len(self.orig), hashlib.sha256(self.orig).hexdigest()),
                    '   `bytes`     : %d bytes, sha256 %s%s -/' % (
                        len(self.data), hashlib.sha256(self.data).hexdigest(),
                        '  (source file with custom sections removed)' if self.stripped else '  (the source file)')],
            code=code, module=self.module_part(), cert=self.cert_part(), entries=self.entries(), fn=fn)
        self.report = {
            'functions': {str(f): {'name': m.func_names.get(f, ''), 'nodes': lifters[f].stats['nodes'],
                                   'instrs': lifters[f].stats['instrs'], 'partial': lifters[f].partial,
                                   'equations': len(lifters[f].eqs)}
                          for f in todo},
            'skipped': {str(f): r for f, r in skipped.items()},
            'equations': neq,
            'exports': {n.decode('utf8', 'replace'): i for n, k, i in m.exports if k == 0},
            'n_imported_funcs': nimp,
            'stripped_custom': self.stripped,
            'decode_cert': 'kernel',
            'certified_bytes': len(self.data),
        }

    def lift(self, only=None):
        """returns the Lean source text of the whole module as one file; fills self.report"""
        self.build(only)
        P = self.parts
        out = list(P['banner']) + list(self.HEADER)
        if len(self.data) > SEQUENTIAL_THRESHOLD:
            out.append('set_option Elab.async false')
        out.append('namespace %s\n' % self.name)
        for f in P['code']:
            out.extend(P['code'][f])
        out.extend(P['module'])
        out.extend(P['cert'])
        out.extend(P['entries'])
        for f in P['fn']:
            out.extend(P['fn'][f])
        out.append('end %s' % self.name)
        out.append('#w2l_audit %s' % self.name)
        return '\n'.join(out) + '\n'
