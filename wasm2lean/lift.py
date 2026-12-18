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


BYTE_CHUNK = 1024
STRIP_THRESHOLD = 32768   # larger files are certified without their custom sections
NATIVE_DECODE_THRESHOLD = 65536   # above this the decode certificate uses native_decide
SEQUENTIAL_THRESHOLD = 8192       # above this the file is checked one declaration at a time


def byte_list(bs):
    """Lean term for a byte string: short ones as a list literal, long ones as
    little-endian numeric literals unpacked by `unpackBytes`"""
    bs = bytes(bs)
    if len(bs) <= 64:
        return nat_list(bs)
    out = '[]'
    starts = list(range(0, len(bs), BYTE_CHUNK))
    for i in reversed(starts):
        ch = bs[i:i + BYTE_CHUNK]
        out = '(unpackBytes %d 0x%s %s)' % (len(ch), ch[::-1].hex() or '0', out)
    return out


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
        self.root = self.wrap(body)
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
    def wrap(self, instrs):
        cl = CodeList(len(self.lists), None)
        self.lists[cl.id] = cl
        out = []
        for ins in instrs:
            if ins[0] in ('block', 'loop'):
                out.append((ins[0], ins[1], self.wrap(ins[2])))
            elif ins[0] == 'if':
                out.append(('if', ins[1], self.wrap(ins[2]), self.wrap(ins[3])))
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


class ModuleLifter:
    def __init__(self, data: bytes, name: str, strip_custom=None, decode_cert=None):
        """strip_custom: True/False, or None = strip only when the file is large.
        The certificate `decode bytes = some module` is about `self.data`: the
        original file, or the file with its custom sections removed."""
        self.orig = data
        self.m = wasmparse.parse(data)
        if strip_custom is None:
            strip_custom = len(data) > STRIP_THRESHOLD
        self.stripped = bool(strip_custom)
        self.data = wasmparse.strip_custom(data) if self.stripped else data
        self.name = name
        # how `decode bytes = some module` is proved: by the kernel alone, or (for very
        # large modules) by `native_decide`, which additionally trusts the Lean compiler
        if decode_cert is None:
            decode_cert = 'native' if len(self.data) > NATIVE_DECODE_THRESHOLD else 'kernel'
        self.decode_cert = decode_cert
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

    def seg_mode(self, mode, fl):
        if mode[0] == 'active':
            return '(.active %d (%s))' % (mode[1], ' ;; '.join([fl.instr_term(i) for i in mode[2]] + ['Instrs.nil']))
        return '.' + mode[0]

    def module_term(self, fl):
        m = self.m
        types = '[' + ', '.join('⟨%s, %s⟩' % (vt_list(p), vt_list(r)) for p, r in m.types) + ']'

        def lim(l):
            return '⟨%d, %s⟩' % (l[0], 'none' if l[1] is None else 'some %d' % l[1])

        def desc(d):
            if d[0] == 'func': return '.func %d' % d[1]
            if d[0] == 'table': return '.table .%s %s' % (d[1], lim(d[2]))
            if d[0] == 'mem': return '.mem %s' % lim(d[1])
            return '.global .%s %s' % (d[1], 'true' if d[2] else 'false')
        imports = '[' + ', '.join('⟨%s, %s, %s⟩' % (nat_list(a), nat_list(b), desc(d)) for a, b, d in m.imports) + ']'
        nimp = m.n_imported_funcs
        funcs = '[' + ',\n      '.join('⟨%d, %s, %s⟩' % (t, vt_list(ls), self.lifters[i + nimp].body_name())
                                        for i, (t, ls, _) in enumerate(m.funcs)) + ']'
        tables = '[' + ', '.join('⟨.%s, %s⟩' % (rt, lim(l)) for rt, l in m.tables) + ']'
        mems = '[' + ', '.join(lim(l) for l in m.mems) + ']'
        globs = '[' + ', '.join('⟨.%s, %s, %s⟩' % (t, 'true' if mu else 'false',
                                 ' ;; '.join([fl.instr_term(i) for i in init] + ['Instrs.nil']))
                                 for t, mu, init in m.globals) + ']'
        exports = '[' + ', '.join('⟨%s, %d, %d⟩' % (nat_list(n), k, i) for n, k, i in m.exports) + ']'
        elems = '[' + ', '.join('⟨%s, [%s]⟩' % (self.seg_mode(mode, fl),
                                 ', '.join('none' if f is None else 'some %d' % f for f in fs))
                                 for mode, fs in m.elems) + ']'
        datas = '[' + ',\n      '.join('⟨%s, %s⟩' % (self.seg_mode(mode, fl), byte_list(b)) for mode, b in m.datas) + ']'
        return ('{ types := %s,\n    imports := %s,\n    funcs := %s,\n    tables := %s,\n    mems := %s,\n'
                '    globals := %s,\n    exports := %s,\n    start := %s,\n    elems := %s,\n    datas := %s,\n'
                '    dataCount := %s }') % (
            types, imports, funcs, tables, mems, globs, exports,
            'none' if m.start is None else 'some %d' % m.start, elems, datas,
            'none' if m.data_count is None else 'some %d' % m.data_count)

    def lift(self, only=None):
        """returns the Lean source text; fills self.report"""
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
        out = []
        import hashlib
        out.append('/- generated by wasm2lean — do not edit')
        out.append('   source file : %d bytes, sha256 %s' % (len(self.orig), hashlib.sha256(self.orig).hexdigest()))
        out.append('   `bytes`     : %d bytes, sha256 %s%s -/' % (
            len(self.data), hashlib.sha256(self.data).hexdigest(),
            '  (source file with custom sections removed)' if self.stripped else '  (the source file)'))
        out.append('import Wasm2Lean')
        out.append('open Wasm2Lean')
        out.append('set_option maxRecDepth 1000000')
        out.append('set_option maxHeartbeats 0')
        out.append('set_option linter.unusedVariables false')
        out.append('set_option autoImplicit false')
        if len(self.data) > SEQUENTIAL_THRESHOLD:
            out.append('set_option Elab.async false')
        out.append('namespace %s\n' % self.name)
        out.append('def bytes : List Nat := %s\n' % byte_list(self.data))
        anyfl = None
        for f, fl in lifters.items():
            out.extend(fl.code_defs())
            anyfl = fl
        if anyfl is None:
            anyfl = FuncLifter.__new__(FuncLifter)
        out.append('\ndef module : Module :=\n  %s\n' % self.module_term(anyfl))
        out.append('/-- The module literal is exactly what the decoder reads from the bytes. -/')
        if self.decode_cert == 'native':
            out.append('theorem decode_eq : decode bytes = some module := by native_decide\n')
        else:
            out.append('theorem decode_eq : decode bytes = some module := by kernel_rfl\n')
        # entries
        for f in range(nimp + len(m.funcs)):
            ps, rs = m.func_type(f)
            ok = all(t in NUMERIC for t in list(ps) + list(rs))
            if not ok:
                continue
            nm = m.func_names.get(f)
            if nm:
                out.append('/-- wasm function %d: `%s` -/' % (f, nm.replace('-/', '- /')))
            out.append('def f%d %s : FRes :=\n  invoke host fuel module %d %s ⟨mem, %s⟩' % (
                f, self.entry_params(f, True), f,
                '[' + ', '.join('.%s a%d' % (t, i) for i, t in enumerate(ps)) + ']',
                '[' + ', '.join('.%s g%d' % (t, i) for i, t in enumerate(self.gtys)) + ']'))
        out.append('')
        neq = 0
        for f in todo:
            fl = lifters[f]
            out.append('/-! ### function %d %s -/' % (f, m.func_names.get(f, '')))
            out.extend(fl.kdefs)
            out.extend(fl.ndefs)
            out.extend(fl.lemmas)
            for nm, params, lhs, rhs, proof in fl.eqs:
                out.append('theorem %s %s :\n    %s =\n    %s := by %s' % (nm, params, lhs, rhs, proof))
                neq += 1
            out.append('')
        out.append('end %s' % self.name)
        out.append('#w2l_audit %s' % self.name)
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
            'decode_cert': self.decode_cert,
            'certified_bytes': len(self.data),
        }
        return '\n'.join(out) + '\n'
