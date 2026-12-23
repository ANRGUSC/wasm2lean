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
import os, re, sys
from dataclasses import dataclass, field
from . import wasmparse
from .simd import vector_op, writes_memory, WIDTH, SCALAR
from .tables import table_op, uses_tables

sys.setrecursionlimit(max(sys.getrecursionlimit(), 200000))

LEAN_TY = {'i32': 'BitVec 32', 'i64': 'BitVec 64', 'f32': 'BitVec 32', 'f64': 'BitVec 64', 'v128': 'BitVec 128',
           'funcref': 'Ref', 'externref': 'Ref'}
BITS = {'i32': 32, 'i64': 64, 'f32': 32, 'f64': 64, 'v128': 128}
VALUES = tuple(LEAN_TY)       # types with a representation

LET_SIZE = 4         # a value written to a local/global is `let`-bound when larger than this
MAX_EXPR = 400       # cut a node when a live expression grows beyond this many nodes
MAX_INSTRS = 200     # cut a node after this many instructions
CHUNK = 48           # instructions per code definition (code that is not lifted)

# leaves of a summary are rendered twice: against an abstract continuation (segment
# lemma) and against the real nodes (node equation)
TOK_O, TOK_I, TOK_U = '\x01O\x02', '\x01I\x02', '\x01U\x02'
# what a call does with a callee that trapped or exited: functions of the store it left
TOK_TF, TOK_XF = '\x01A\x02', '\x01B\x02'
LEAF_RE = re.compile('\x01(\\d+|[OIUAB])\x02')
ABS_FIXED = {'O': '(k .oof)', 'I': '(k .invalid)', 'U': '(k .unsupported)',
             'A': '(fun st => k (.trap st))', 'B': '(fun x st => k (.exit x st))'}
CONC_FIXED = {'O': '.oof', 'I': '.invalid', 'U': '.unsupported',
              'A': '(fun st => .trap st)', 'B': '(fun x st => .exit x st)'}


# The functions of WASI preview 1 that the model has (lean/Wasm2Lean/Wasi.lean, `Fn`), and those that
# return nothing through memory (`Fn.writes = false`).  Untrusted: Lean checks `Wasi.importsOK`.
WASI_FNS = frozenset("""args_get args_sizes_get environ_get environ_sizes_get clock_res_get clock_time_get fd_advise fd_allocate
fd_close fd_datasync fd_fdstat_get fd_fdstat_set_flags fd_filestat_get fd_filestat_set_size fd_pread fd_prestat_get
fd_prestat_dir_name fd_pwrite fd_read fd_readdir fd_renumber fd_seek fd_sync fd_tell fd_write path_create_directory
path_filestat_get path_open path_remove_directory path_rename path_unlink_file proc_exit random_get sched_yield""".split())
WASI_NOWRITE = frozenset("""fd_advise fd_allocate fd_close fd_datasync fd_fdstat_set_flags fd_filestat_set_size fd_renumber fd_sync
path_create_directory path_remove_directory path_rename path_unlink_file proc_exit sched_yield""".split())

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
    return E('none' if ty in ('funcref', 'externref') else '%d#%d' % (v, BITS[ty]))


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

    def __init__(self, stack, locals_, mem, globals_, w='w'):
        self.stack = stack        # list of (E, ty), bottom .. top
        self.locals = locals_     # list of E
        self.mem = mem            # str
        self.globals = globals_   # list of E
        self.w = w                # str: the world (host state and trace of host calls)

    def copy(self):
        return St(list(self.stack), list(self.locals), self.mem, list(self.globals), self.w)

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


def _tune(name, default):
    """sizes can be overridden from the environment (tests force the composed paths)"""
    return int(os.environ.get('W2L_' + name, default))


LEAF_BYTES = _tune('LEAF_BYTES', 1024)     # bytes decoded by one kernel evaluation (a sequence with everything nested in it)
RUN_INSTRS = _tune('RUN_INSTRS', 256)      # ... and at most this many instructions at the top level of the sequence
GROUP_ITEMS = _tune('GROUP_ITEMS', 32)     # items of a vector section decoded by one kernel evaluation
GROUP_BYTES = _tune('GROUP_BYTES', 512)
FUNC_GROUP = _tune('FUNC_GROUP', 32)       # functions per group of the function / code sections (kept aligned)
GROUP_CODE = _tune('GROUP_CODE', 8192)     # ... and at most about this many bytes of code
BATCH_CODE = _tune('BATCH_CODE', 24576)    # bytes of code per file when a module is written as several files
# A batch is one function or more; one function can be far larger than BATCH_CODE (tree-sitter's
# lexer: 9.8 MB of Lean).  Lean keeps 3 to 5 MB per equation of such a function until the end of
# the file, so its equations go to files of their own, at most EQ_FILE_BYTES each, when the node
# functions and equations of a batch exceed FN_FILE_BYTES.
FN_FILE_BYTES = _tune('FN_FILE_BYTES', 3 << 20)
EQ_FILE_BYTES = _tune('EQ_FILE_BYTES', 2 << 20)
BLOCK = 256                                # bytes per numeric literal of the file
SUBTREE = 16                               # blocks per named subtree of the file
SEQUENTIAL_THRESHOLD = 8192                # above this a file is checked one declaration at a time
SPLIT_THRESHOLD = _tune('SPLIT_THRESHOLD', 32768)   # above this a module is written as several files by default

# a decode fact checked by one kernel evaluation of a parser on a byte range of the file
LEAF = 'Decode.Reads.leaf krfl% (fun _ => krfl%)'
PLEAF = 'Decode.Parses.leaf krfl% (fun _ => krfl%)'


def hexnat(bs):
    """bytes as one little-endian numeric literal (see `unpackBytes`)"""
    bs = bytes(bs)
    return '0x' + bs[::-1].hex() if bs else '0'


def leaf(parser, a, b, value):
    """a leaf fact as a term: `parser` reads `value` from the bytes [a, b) of the file"""
    return '(%s : Decode.Reads file %s %d %d %s)' % (LEAF, parser, a, b, value)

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
        if op == 'select': return '.select' if len(ins) == 1 else '.select (some .%s)' % ins[1]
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
    # Every fact is about a byte range [a, b) of the file (lean/Wasm2Lean/Slice.lean).
    # A sequence of at most LEAF_BYTES bytes is decoded by one kernel evaluation, with
    # everything nested in it; a longer one is composed from such leaves by the lemmas of
    # lean/Wasm2Lean/Cert.lean, along the code constants of the function.
    def dstart(self, L, pos):
        """byte offset where the code of `L` from `pos` starts"""
        return L.spans[pos][0] if pos < len(L.instrs) else L.end - 1

    def dmeasure(self):
        """fuel the decoder needs for every suffix of every list"""
        self.dfuel = {}

        def go(L):
            n = len(L.instrs)
            fu = [1] * (n + 1)
            for p in range(n - 1, -1, -1):
                ins = L.instrs[p]
                if ins[0] in ('block', 'loop'):
                    go(ins[2])
                    fu[p] = max(self.dfuel[ins[2].id][0], fu[p + 1]) + 1
                elif ins[0] == 'if':
                    go(ins[2])
                    if ins[3].virtual:
                        fu[p] = max(self.dfuel[ins[2].id][0], fu[p + 1]) + 1
                    else:
                        go(ins[3])
                        fu[p] = max(self.dfuel[ins[2].id][0], max(self.dfuel[ins[3].id][0], fu[p + 1])) + 1
                else:
                    fu[p] = fu[p + 1] + 1
            self.dfuel[L.id] = fu
        go(self.root)

    def nested_fuel(self, ins):
        """fuel for the bodies of a structured instruction"""
        if ins[0] in ('block', 'loop'):
            return self.dfuel[ins[2].id][0]
        if ins[0] == 'if':
            f = self.dfuel[ins[2].id][0]
            return f if ins[3].virtual else max(f, self.dfuel[ins[3].id][0])
        return 0

    def inline_term(self, L, pos):
        """Lean term of the code of `L` from `pos`: instructions up to the next code constant"""
        parts = []
        n = len(L.instrs)
        p = pos
        while True:
            if p >= n:
                parts.append('Instrs.nil')
                break
            if (L.id, p) in self.consts:
                parts.append(self.cname(L, p))
                break
            parts.append(self.inline_instr(L.instrs[p]))
            p += 1
        return ' ;; '.join(parts)

    def inline_instr(self, ins):
        op = ins[0]
        if op in ('block', 'loop'):
            return '.%s %s (%s)' % (op, bt_term(ins[1]), self.inline_term(ins[2], 0))
        if op == 'if':
            return '.ite %s (%s) (%s)' % (bt_term(ins[1]), self.inline_term(ins[2], 0), self.inline_term(ins[3], 0))
        return self.instr_term(ins)

    def daux(self, stmt, proof):
        """a leaf fact as a theorem of its own: one kernel evaluation per declaration"""
        name = '%s.q%d' % (self.F, self.dq)
        self.dq += 1
        self.dout.append('theorem %s : %s := %s' % (name, stmt, proof))
        return name

    def dfact(self, L, pos):
        """the theorem `Parses file dc c a b <constant> t` for a code constant: (name, c)"""
        key = (L.id, pos)
        r = self.dfacts.get(key)
        if r is None:
            name = '%s.p%d%s' % (self.F, L.id, '_%d' % pos if pos else '')
            a, b = self.dstart(L, pos), L.end
            if b - a <= LEAF_BYTES:
                c, proof = self.dfuel[L.id][pos], PLEAF
            else:
                proof, c = self.dwalk(L, pos, True)
                proof = 'by kernel_exact ' + proof
            self.dout.append('theorem %s : Decode.Parses file %s %d %d %d %s %d := %s' % (
                name, self.ml.dc_term, c, a, b, self.cname(L, pos), L.term, proof))
            r = self.dfacts[key] = (name, c)
        return r

    def dwalk(self, L, pos, top=False):
        """proof of `Parses file dc c a b <code of L from pos> t`: (term, c)"""
        dc = self.ml.dc_term
        n = len(L.instrs)
        if not top:
            if pos < n and (L.id, pos) in self.consts:
                return self.dfact(L, pos)
            a, b = self.dstart(L, pos), L.end
            if b - a <= LEAF_BYTES:
                c = self.dfuel[L.id][pos]
                return self.daux('Decode.Parses file %s %d %d %d (%s) %d' % (
                    dc, c, a, b, self.inline_term(L, pos), L.term), PLEAF), c
        a0 = self.dstart(L, pos)
        p, k, f = pos, 0, 0
        big = False
        while p < n:
            if p > pos and (L.id, p) in self.consts:
                break
            ins, sp = L.instrs[p], L.spans[p]
            structured = ins[0] in ('block', 'loop', 'if')
            if structured and sp[1] - sp[0] > LEAF_BYTES:
                big = True
                break
            if k > 0 and (sp[1] - a0 > LEAF_BYTES or k >= RUN_INSTRS):
                break
            if structured:
                f = max(f, self.nested_fuel(ins))
            p += 1
            k += 1
        items = '[' + ', '.join(self.inline_instr(i) for i in L.instrs[pos:p]) + ']'
        if p >= n:
            nm = self.daux('Decode.Reads file (Decode.itemsEnd %s %d %d) %d %d (%s, %d)' % (
                dc, f, k, a0, L.end, items, L.term), LEAF)
            return '(Decode.Parses.items_end %s)' % nm, max(f, 1) + k
        if not big:
            nm = self.daux('Decode.Reads file (Decode.items %s %d %d) %d %d %s' % (
                dc, f, k, a0, L.spans[p][0], items), LEAF)
            rest, c = self.dwalk(L, p)
            return '(Decode.Parses.items %s %s)' % (nm, rest), max(f, c) + k
        ins, sp = L.instrs[p], L.spans[p]
        opc = {'block': 2, 'loop': 3, 'if': 4}[ins[0]]
        nm = self.daux('Decode.Reads file (Decode.itemsHdr %s %d %d) %d %d (%s, %d, %s)' % (
            dc, f, k, a0, sp[2], items, opc, bt_term(ins[1])), LEAF)
        b1, c1 = self.dwalk(ins[2], 0)
        if ins[0] == 'if' and not ins[3].virtual:
            b2, c2 = self.dwalk(ins[3], 0)
            rest, c3 = self.dwalk(L, p + 1)
            return ('(Decode.Parses.items_ite_else %s %s %s %s)' % (nm, b1, b2, rest),
                    max(f, max(c1, max(c2, c3)) + 1) + k)
        rest, c2 = self.dwalk(L, p + 1)
        lem = {'block': 'items_block', 'loop': 'items_loop', 'if': 'items_ite'}[ins[0]]
        return '(Decode.Parses.%s %s %s %s)' % (lem, nm, b1, rest), max(f, max(c1, c2) + 1) + k

    def decode_defs(self):
        """decode facts of the function; the last one, `F.code`, is the fact for its entry
        in the code section.  Call after code_defs."""
        self.dmeasure()
        self.dfacts, self.dout, self.dq = {}, [], 0
        dc = self.ml.dc_term
        cl = self.cl
        a, m1, m2, b = cl['start'], cl['body'], cl['locals_end'], cl['end']
        stmt = 'theorem %s.code : Decode.Reads file (Decode.code %s) %d %d (%s, %s) := ' % (
            self.F, dc, a, b, vt_list(self.decl_locals), self.body_name())
        if b - a <= LEAF_BYTES:
            self.dout.append(stmt + LEAF)
        else:
            pn, c = self.dfact(self.root, 0) if self.root.instrs else self.dwalk(self.root, 0)
            decls = '[' + ', '.join('(%d, .%s)' % d for d in cl['decls']) + ']'
            self.dout.append(stmt + 'by kernel_exact (Decode.Reads.code %s %s %s krfl%% krfl%% krfl%%)' % (
                leaf('Decode.u32', a, m1, '%d' % (b - m1)),
                leaf('(Decode.vec Decode.localDecl)', m1, m2, decls), pn))
        return self.dout

    # ---------- parameters ----------
    def lf_params(self, n):
        return ''.join(' (lf%d : Nat)' % i for i in range(n))

    def lf_args(self, n):
        return ''.join(' lf%d' % i for i in range(n))

    def state_params(self, stack_types, lo=0):
        s = ' (mem : Mem) (w : World σ)'
        s += ''.join(' (g%d : %s)' % (i, LEAN_TY[t]) for i, t in enumerate(self.gtys))
        s += ''.join(' (l%d : %s)' % (i, LEAN_TY[t]) for i, t in enumerate(self.ltys))
        s += ''.join(' (s%d : %s)' % (i, LEAN_TY[t]) for i, t in enumerate(stack_types) if i >= lo)
        return s

    def state_vars(self, stack_types, lo=0):
        s = ' mem w'
        s += ''.join(' g%d' % i for i in range(len(self.gtys)))
        s += ''.join(' l%d' % i for i in range(len(self.ltys)))
        s += ''.join(' s%d' % i for i in range(lo, len(stack_types)))
        return s

    def fresh_state(self, stack_types):
        return St([(E('s%d' % i), t) for i, t in enumerate(stack_types)],
                  [E('l%d' % i) for i in range(len(self.ltys))], 'mem',
                  [E('g%d' % i) for i in range(len(self.gtys))])

    def state_args(self, st, stack):
        s = ' ' + st.mem + ' ' + st.w
        s += ''.join(' ' + e.s for e in st.globals)
        s += ''.join(' ' + e.s for e in st.locals)
        s += ''.join(' ' + e.s for e, _ in stack)
        return s

    def vals(self, pairs):
        return '[' + ', '.join('.%s %s' % (t, e) for e, t in pairs) + ']'

    def store_term(self, mem, globs, w):
        return '⟨%s, %s, %s⟩' % (mem, self.vals(list(zip(globs, self.gtys))), w)

    def trap_leaf(self, st):
        """a trap in state `st`: it carries the store of that state (memory, globals, world).
        Call it before the instruction's own effect is applied to `st`."""
        term = '(.trap %s)' % self.store_term(st.mem, st.globals, st.w)
        return self.leaf('(k %s)' % term, term)

    def cfg(self, st, stack):
        """configuration of one block level: `stack` is that level's operand stack, bottom first"""
        return '⟨%s, %s, %s⟩' % (self.vals(list(reversed(stack))), self.vals(list(zip(st.locals, self.ltys))),
                                 self.store_term(st.mem, st.globals, st.w))

    def config_vars(self, frame, stack_types):
        h = len(stack_types)
        stk = '[' + ', '.join('.%s s%d' % (stack_types[i], i) for i in reversed(range(frame.base, h))) + ']'
        loc = '[' + ', '.join('.%s l%d' % (t, i) for i, t in enumerate(self.ltys)) + ']'
        glb = '[' + ', '.join('.%s g%d' % (t, i) for i, t in enumerate(self.gtys)) + ']'
        return '⟨%s, %s, ⟨mem, %s, w⟩⟩' % (stk, loc, glb)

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
        params = '{σ : Type} (host : Host σ) (fuel : Nat)' + self.lf_params(ch.nloops) + \
                 ''.join(' (s%d : %s)' % (i, LEAN_TY[t]) for i, t in enumerate(ch.slot_types))
        if kind == 'loop':
            ch.d = fr.nloops
            ch.body = ins[2]
            bodyc = self.cname(ins[2], 0)
            if len(ins[2].instrs) > 0:
                self.need.add((ins[2].id, 0))
            ch.lp = (bodyc, np_, nr, below, kseq)
            self.kdefs.append('defnode %s %s : Res σ → FRes σ :=\n  loopStepK (loopK (fun c kk => execK %s %s c kk) %d %d %s %s lf%d) %d %d %s %s'
                              % (ch.kname, params, bodyc, self.ENV, np_, nr, below, kseq, ch.d, np_, nr, below, kseq))
        else:
            # the continuation as a function of the parent continuation and of the code after the block
            ch.kaname = '%s.KA%d' % (self.F, n)
            slots = range(fr.base, base)
            self.kdefs.append('defnode %s {σ : Type} (host : Host σ) (fuel : Nat) (k : Res σ → FRes σ) (after : Instrs)%s : Res σ → FRes σ :=\n'
                              '  blockK %d %s (seqK (fun c => execK after %s c k) k)'
                              % (ch.kaname, ''.join(' (s%d : %s)' % (i, LEAN_TY[ch.slot_types[i]]) for i in slots),
                                 nr, below, self.ENV))
            self.kdefs.append('defnode %s %s : Res σ → FRes σ :=\n  %s host fuel %s %s%s'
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
            self.ndefs.append('defnode %s {σ : Type} (host : Host σ) (fuel : Nat)%s%s : FRes σ :=\n  execK %s %s %s %s'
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
            self.ndefs.append('defnode %s {σ : Type} (host : Host σ) (fuel : Nat)%s%s : FRes σ :=\n  loopK (fun c kk => execK %s %s c kk) %d %d %s %s lf%d %s'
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
        return '.ok %s %s' % (self.vals(self.top(st, len(self.ft[1]))), self.store_term(st.mem, st.globals, st.w))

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
                return self.trap_leaf(st)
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
            elif op == 'call' or op == 'call_indirect' or (op == 'other' and table_op(ins, self.m) is not None):
                if op == 'call':
                    ps, rs = self.m.func_type(ins[1])
                elif op == 'other':
                    top, ps, rs = table_op(ins, self.m)
                else:
                    ps, rs = self.m.types[ins[1]]
                    idx, _ = S.pop()
                n = len(ps)
                args = S[len(S) - n:] if n else []
                del S[len(S) - n:]
                store = self.store_term(st.mem, st.globals, st.w)
                if op == 'call_indirect':
                    callee = 'callIndirectFn %s %d ⟨%s, %s⟩ %s %s %s' % (
                        self.ENV, ins[2], vt_list(ps), vt_list(rs), idx, self.vals(args), store)
                elif op == 'other':
                    callee = 'tableFn %s %s %s %s' % (self.ENV, top, self.vals(args), store)
                elif ins[1] < self.m.n_imported_funcs:
                    callee = 'hostCall host %d %s %s' % (ins[1], self.vals(args), store)
                else:
                    callee = 'f%d host fuel %s %s%s%s' % (ins[1], st.mem, st.w, ''.join(' ' + g.s for g in st.globals),
                                                        ''.join(' ' + e.s for e, _ in args))
                r = ctx.name('r'); mv = ctx.name('mem'); gv = ctx.name('gs'); wv = ctx.name('w')
                for k, t in enumerate(rs):
                    if t not in VALUES: raise Unsupported('result type ' + t)
                    S.append((E(proj(r, k, len(rs))), t))
                st.mem = mv
                st.w = wv
                st.globals = [E(proj(gv, k, len(self.gtys))) for k in range(len(self.gtys))]
                rest = self.seq(L, pos + 1, st, fr, ctx)
                return 'callRetK %s %s (%s) (fun (%s : %s) (%s : Mem) (%s : %s) (%s : World σ) => %s) %s %s %s %s %s' % (
                    vt_list(rs), vt_list(self.gtys), callee, r, tuple_ty(rs), mv, gv, tuple_ty(self.gtys), wv, rest,
                    TOK_TF, TOK_XF, TOK_O, TOK_I, TOK_U)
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
                tw = self.trap_leaf(st)
                rest = self.seq(L, pos + 1, st, fr, ctx)
                return 'optK (Mem.%s %s (BitVec.toNat %s + %d)) (fun %s => %s) %s' % (fn, cur, a, ins[3], x, rest, tw)
            elif op == 'store':
                v, _ = S.pop(); a, _ = S.pop()
                fn, conv = STORES[ins[1]]
                mv = ctx.name('mem')
                old = st.mem
                tw = self.trap_leaf(st)      # the store before the write
                st.mem = mv
                rest = self.seq(L, pos + 1, st, fr, ctx)
                return 'optK (Mem.%s %s (BitVec.toNat %s + %d) %s) (fun %s => %s) %s' % (
                    fn, old, a, ins[3], (conv % v) if conv else v, mv, rest, tw)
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
                mv = ctx.name('mem'); old = st.mem
                tw = self.trap_leaf(st)      # the store before the write
                st.mem = mv
                rest = self.seq(L, pos + 1, st, fr, ctx)
                return 'optK (Mem.copy %s (BitVec.toNat %s) (BitVec.toNat %s) (BitVec.toNat %s)) (fun %s => %s) %s' % (
                    old, d, s, n, mv, rest, tw)
            elif op == 'memory.fill':
                n, _ = S.pop(); v, _ = S.pop(); d, _ = S.pop()
                mv = ctx.name('mem'); old = st.mem
                tw = self.trap_leaf(st)      # the store before the write
                st.mem = mv
                rest = self.seq(L, pos + 1, st, fr, ctx)
                return 'optK (Mem.fill %s (BitVec.toNat %s) %s (BitVec.toNat %s)) (fun %s => %s) %s' % (
                    old, d, v, n, mv, rest, tw)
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
                    tw = self.trap_leaf(st)
                    rest = self.seq(L, pos + 1, st, fr, ctx)
                    if o == 'divS':
                        return 'bif %s.isZero %s then %s else (bif %s.divSOvf %s %s then %s else (%s))' % (
                            ns, b, tw, ns, a, b, tw, rest)
                    return 'bif %s.isZero %s then %s else (%s)' % (ns, b, tw, rest)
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
            elif op in ('fnum', 'other') and float_op(ins) is not None:
                fo = float_op(ins)
                kind = fo[0]
                if kind == 'rel':
                    b, _ = S.pop(); a, _ = S.pop()
                    S.append((E('(I32.ofBool (%s.rel .%s %s %s))' % (FNS[fo[1]], fo[2], a, b), a.n + b.n + 2), 'i32'))
                elif kind == 'un':
                    a, _ = S.pop()
                    S.append((E('(%s.unop host.nan .%s %s)' % (FNS[fo[1]], fo[2], a), a.n + 1), fo[1]))
                elif kind == 'bin':
                    b, _ = S.pop(); a, _ = S.pop()
                    S.append((E('(%s.binop host.nan .%s %s %s)' % (FNS[fo[1]], fo[2], a, b), a.n + b.n + 1), fo[1]))
                elif kind == 'trunc':
                    _, dst, src, sg = fo
                    a, _ = S.pop()
                    x = ctx.name('x')
                    S.append((E(x), dst))
                    tw = self.trap_leaf(st)
                    rest = self.seq(L, pos + 1, st, fr, ctx)
                    return 'optK (%s.toI%s %s %s) (fun %s => %s) %s' % (
                        FNS[src], dst[1:], 'true' if sg else 'false', a, x, rest, tw)
                elif kind == 'truncSat':
                    _, dst, src, sg = fo
                    a, _ = S.pop()
                    S.append((E('(%s.toI%sSat %s %s)' % (FNS[src], dst[1:], 'true' if sg else 'false', a), a.n + 1), dst))
                elif kind == 'convert':
                    _, dst, src, sg = fo
                    a, _ = S.pop()
                    S.append((E('(%s.ofI%s %s %s)' % (FNS[dst], src[1:], 'true' if sg else 'false', a), a.n + 1), dst))
                elif kind == 'demote':
                    a, _ = S.pop()
                    S.append((E('(F32.demote host.nan %s)' % a, a.n + 1), 'f32'))
                else:
                    a, _ = S.pop()
                    S.append((E('(F64.promote host.nan %s)' % a, a.n + 1), 'f64'))
            elif op == 'other' and vector_op(ins) is not None:
                out = self.vector(vector_op(ins), L, pos, st, fr, ctx)
                if out is not None:
                    return out
            elif op == 'other' and ins[1] == 0xD0:
                S.append((E('none'), 'externref' if ins[3][0] == 0x6F else 'funcref'))
            elif op == 'other' and ins[1] == 0xD1:
                a, _ = S.pop()
                S.append((E('(I32.ofBool (Option.isNone %s))' % a, a.n + 1), 'i32'))
            elif op == 'other' and ins[1] == 0xD2:
                S.append((E('(some (host.inst, %d))' % ins[3][0]), 'funcref'))
            elif op in ('fnum', 'other'):
                seg.stops[L.id] = ('xfer', pos)
                self.partial = True
                return TOK_U
            else:
                raise Unsupported(op)
            pos += 1

    def vector(self, v, L, pos, st, fr, ctx):
        """one vector instruction (mirrors `vopK` of the semantics): the term of the rest of the
        segment when the instruction touches memory, None when it only changes the stack"""
        S = st.stack
        kind = v[0]

        def access(fn, a, off, mk, extra=''):
            # a read: `mk` turns the variable into the new top of the stack
            x = ctx.name('x')
            S.append((mk(x), 'v128'))
            cur = st.mem
            tw = self.trap_leaf(st)
            rest = self.seq(L, pos + 1, st, fr, ctx)
            return 'optK (Mem.%s %s (BitVec.toNat %s + %d)) (fun %s => %s) %s' % (fn, cur, a, off, x, rest, tw)

        def write(fn, a, off, val):
            mv = ctx.name('mem')
            old = st.mem
            tw = self.trap_leaf(st)      # the store before the write
            st.mem = mv
            rest = self.seq(L, pos + 1, st, fr, ctx)
            return 'optK (Mem.%s %s (BitVec.toNat %s + %d) %s) (fun %s => %s) %s' % (fn, old, a, off, val, mv, rest, tw)

        def narrow(s, a):
            return '(BitVec.setWidth %d %s)' % (WIDTH[s], a) if s in ('i8x16', 'i16x8') else str(a)
        if kind == 'const':
            S.append((lit('v128', v[1]), 'v128'))
        elif kind == 'splat':
            a, _ = S.pop()
            S.append((E('(V128.splat %d %s)' % (WIDTH[v[1]], narrow(v[1], a)), a.n + 1), 'v128'))
        elif kind == 'extract':
            a, _ = S.pop()
            t = '(V128.get %d %d %s)' % (WIDTH[v[1]], v[3], a)
            if v[1] in ('i8x16', 'i16x8'):
                t = '(BitVec.%s 32 %s)' % ('signExtend' if v[2] else 'setWidth', t)
            S.append((E(t, a.n + 1), SCALAR[v[1]]))
        elif kind == 'replace':
            a, _ = S.pop(); x, _ = S.pop()
            S.append((E('(V128.set %d %d %s %s)' % (WIDTH[v[1]], v[2], x, narrow(v[1], a)), a.n + x.n + 1), 'v128'))
        elif kind == 'un':
            a, _ = S.pop()
            S.append((E('(V128.un host.nan %s %s)' % (v[1], a), a.n + 1), 'v128'))
        elif kind == 'bin':
            b, _ = S.pop(); a, _ = S.pop()
            S.append((E('(V128.bin host.nan %s %s %s)' % (v[1], a, b), a.n + b.n + 1), 'v128'))
        elif kind == 'bitselect':
            c, _ = S.pop(); b, _ = S.pop(); a, _ = S.pop()
            S.append((E('(V128.bitselect %s %s %s)' % (a, b, c), a.n + b.n + c.n + 1), 'v128'))
        elif kind == 'shift':
            n, _ = S.pop(); a, _ = S.pop()
            S.append((E('(V128.shift %s %s %s)' % (v[1], a, n), a.n + n.n + 1), 'v128'))
        elif kind == 'test':
            a, _ = S.pop()
            S.append((E('(V128.test %s %s)' % (v[1], a), a.n + 1), 'i32'))
        elif kind == 'load':
            a, _ = S.pop()
            k = v[1]
            if k[0] == 'full':
                return access('load128', a, v[2], lambda x: E(x))
            if k[0] == 'extend':
                return access('load64', a, v[2], lambda x: E('(V128.widen .%s %s %s)' % (k[1], 'true' if k[2] else 'false', x), 2))
            if k[0] == 'splat':
                w = WIDTH[k[1]]
                return access('load%d' % w, a, v[2], lambda x: E('(V128.splat %d %s)' % (w, x), 2))
            return access('load%d' % k[1], a, v[2], lambda x: E('(BitVec.setWidth 128 %s)' % x, 2))
        elif kind == 'loadLane':
            x0, _ = S.pop(); a, _ = S.pop()
            w = WIDTH[v[1]]
            return access('load%d' % w, a, v[2], lambda x: E('(V128.set %d %d %s %s)' % (w, v[3], x0, x), x0.n + 1))
        elif kind == 'store':
            x, _ = S.pop(); a, _ = S.pop()
            return write('store128', a, v[1], x)
        else:
            x, _ = S.pop(); a, _ = S.pop()
            w = WIDTH[v[1]]
            return write('store%d' % w, a, v[2], '(V128.get %d %d %s)' % (w, v[3], x))
        return None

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
        self.lemmas.append('theorem %s.seg {σ : Type} (host : Host σ) (fuel : Nat) (k : Res σ → FRes σ)%s%s :\n    execK %s %s %s k =\n    %s := by kernel_rfl'
                           % (nd.name, hole_params, self.state_params(ts, fr.base), gapp, self.ENV,
                              self.config_vars(fr, ts), self.render(body, 0)))
        conc = self.render(body, 1)
        inst = '%s.seg host fuel %s%s%s' % (nd.name, self.kapp(fr), hole_consts, self.state_vars(ts, fr.base))
        if nd.kind == 'plain':
            params = '{σ : Type} (host : Host σ) (fuel : Nat)' + self.lf_params(fr.nloops) + self.state_params(ts)
            lhs = '%s host fuel%s%s' % (nd.name, self.lf_args(fr.nloops), self.state_vars(ts))
            self.eqs.append((nd.name + '.eq', params, lhs, conc, 'kernel_exact (%s)' % inst))
        else:
            bodyc, np_, nr, below, kseq = fr.lp
            outer = self.lf_params(fr.d)
            params0 = '{σ : Type} (host : Host σ) (fuel : Nat)' + outer + self.state_params(ts)
            lhs0 = '%s host fuel%s 0%s' % (nd.name, self.lf_args(fr.d), self.state_vars(ts))
            self.eqs.append((nd.name + '.eq_zero', params0, lhs0, '.oof', 'kernel_rfl'))
            params = '{σ : Type} (host : Host σ) (fuel : Nat)' + self.lf_params(fr.nloops) + self.state_params(ts)
            lhs = '%s host fuel%s (lf%d + 1)%s' % (nd.name, self.lf_args(fr.d), fr.d, self.state_vars(ts))
            cfgv = self.config_vars(fr, ts)
            step = 'loopK_succ (fun c kk => execK %s %s c kk) %d %d %s %s lf%d %s' % (
                bodyc, self.ENV, np_, nr, below, kseq, fr.d, cfgv)
            mid = 'execK %s %s %s %s' % (bodyc, self.ENV, cfgv, self.kapp(fr))
            self.eqs.append((nd.name + '.eq_succ', params, lhs, conc,
                             'kernel_trans (%s) via (%s) with (%s)' % (step, mid, inst)))

    def lift(self):
        for t in self.ltys + list(self.ft[1]):
            if t not in VALUES:
                raise Unsupported('type ' + t)
        F = self.F
        top = Frame(kind='func', base=0, np=0, nr=len(self.ft[1]), kname='%s.K0' % F)
        self.kdefs.append('defnode %s.K0 {σ : Type} : Res σ → FRes σ := finishK %d' % (F, len(self.ft[1])))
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
                         'kernel_exact (invoke_succ_at host fuel module %d %s ⟨mem, %s, w⟩ ⟨%d, %s, %s⟩ %d %d %s '
                         '(by kernel_rfl) %s (by kernel_rfl) (by kernel_rfl))'
                         % ((self.fidx, args, glob, self.tidx, vt_list(self.decl_locals), self.body_name())
                            + self.ml.func_slot(self.fidx))))
        while self.work:
            self.lift_node(self.work.pop(0))
        self.stats['nodes'] = len(self.nodes)
        self.lifted = True


# ---------- float instructions (mirrors `FOp.ofOpcode`, `FOp.ofOther` of the semantics) ----------
FNS = {'f32': 'F32', 'f64': 'F64'}
FUN = ('abs', 'neg', 'ceil', 'floor', 'trunc', 'nearest', 'sqrt')
FBIN = ('add', 'sub', 'mul', 'div', 'min', 'max', 'copysign')
FREL = ('eq', 'ne', 'lt', 'gt', 'le', 'ge')


def float_op(ins):
    """('rel'|'un'|'bin', type, op) | ('trunc'|'truncSat'|'convert', dst, src, signed) |
    ('demote',) | ('promote',), or None when the instruction is not a float instruction"""
    if ins[0] == 'other':
        if ins[1] == 0xFC and ins[2] < 8 and not ins[3]:
            sub = ins[2]
            return ('truncSat', 'i32' if sub < 4 else 'i64', 'f32' if sub % 4 < 2 else 'f64', sub % 2 == 0)
        return None
    o = ins[1]
    if 0x5B <= o <= 0x60: return ('rel', 'f32', FREL[o - 0x5B])
    if 0x61 <= o <= 0x66: return ('rel', 'f64', FREL[o - 0x61])
    if 0x8B <= o <= 0x91: return ('un', 'f32', FUN[o - 0x8B])
    if 0x92 <= o <= 0x98: return ('bin', 'f32', FBIN[o - 0x92])
    if 0x99 <= o <= 0x9F: return ('un', 'f64', FUN[o - 0x99])
    if 0xA0 <= o <= 0xA6: return ('bin', 'f64', FBIN[o - 0xA0])
    if 0xA8 <= o <= 0xAB: return ('trunc', 'i32', 'f32' if o < 0xAA else 'f64', (o - 0xA8) % 2 == 0)
    if 0xAE <= o <= 0xB1: return ('trunc', 'i64', 'f32' if o < 0xB0 else 'f64', (o - 0xAE) % 2 == 0)
    if 0xB2 <= o <= 0xB5: return ('convert', 'f32', 'i32' if o < 0xB4 else 'i64', (o - 0xB2) % 2 == 0)
    if o == 0xB6: return ('demote',)
    if 0xB7 <= o <= 0xBA: return ('convert', 'f64', 'i32' if o < 0xB9 else 'i64', (o - 0xB7) % 2 == 0)
    if o == 0xBB: return ('promote',)
    return None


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


def blob_lines(data):
    """the file as a tree of numeric literals, `file : Decode.File` and `bytes`"""
    n = len(data)
    nb = max(1, (n + BLOCK - 1) // BLOCK)
    depth = (nb - 1).bit_length()

    def tree(lo, hi, named, ind):
        if lo >= nb:
            return '(.leaf 0)'
        if hi - lo == 1:
            return '(.leaf %s)' % hexnat(data[lo * BLOCK:(lo + 1) * BLOCK])
        if named and hi - lo == SUBTREE:
            return 'blob.t%d' % (lo // SUBTREE)
        mid = (lo + hi) // 2
        sep = '\n' + ' ' * ind
        return '(.node%s%s%s%s)' % (sep, tree(lo, mid, named, ind + 1), sep, tree(mid, hi, named, ind + 1))
    out = ['/-! ### the file: %d bytes, as numeric literals of %d bytes (least significant byte first)' % (n, BLOCK),
           '    at the leaves of a binary tree -/']
    named = (1 << depth) > SUBTREE
    if named:
        for i in range(0, nb, SUBTREE):
            out.append('def blob.t%d : Decode.Blob :=\n  %s' % (i // SUBTREE, tree(i, i + SUBTREE, False, 3)))
    out.append('def blob.root : Decode.Blob :=\n  %s' % tree(0, 1 << depth, named, 3))
    out.append('/-- The file. -/')
    out.append('def file : Decode.File := ⟨blob.root, %d, %d⟩' % (depth, n))
    out.append('/-- The bytes of the file. -/')
    out.append('def bytes : List Nat := file.bytes\n')
    return out


class ModuleLifter:
    """Lifts one module.  The output has these parts, which `lift` joins into one file
    and `lift_files` writes as several files that are checked in parallel:

      blob          the file as a tree of numeric literals (`file`, `bytes`);
      code parts    per function: its code (constants and segment code) and the facts
                    that it is what the decoder reads from its byte range of the file;
      group parts   per group of functions: its part of the function and code sections;
      module part   the module literal, the decode facts of the sections, and
                    `decode_eq : decode bytes = some module`;
      function parts  per function: node functions, segment lemmas, equations.

    The decode certificate is assembled from small kernel-checked facts about byte
    ranges of the file (see lean/Wasm2Lean/Slice.lean and Cert.lean): each fact is one
    kernel evaluation over at most about a kilobyte, so the certificate is checked by
    the kernel alone at any module size, in time linear in the file size."""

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
            if t not in VALUES:
                raise Unsupported('global type ' + t)
        self.report = {}
        self.frame_tamper = None        # negative controls replace the computed effects
        self.wasi_tamper = None
        self.wasi_frames = True         # also analyse under the WASI interface contract

    def entry_params(self, f, fuel):
        ps, _ = self.m.func_type(f)
        s = '{σ : Type} (host : Host σ)' + (' (fuel : Nat)' if fuel else '') + ' (mem : Mem) (w : World σ)'
        s += ''.join(' (g%d : %s)' % (i, LEAN_TY[t]) for i, t in enumerate(self.gtys))
        s += ''.join(' (a%d : %s)' % (i, LEAN_TY[t]) for i, t in enumerate(ps))
        return s

    def entry_vars(self, f):
        ps, _ = self.m.func_type(f)
        return ' mem w' + ''.join(' g%d' % i for i in range(len(self.gtys))) + ''.join(' a%d' % i for i in range(len(ps)))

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
            return ['⟨%s, [%s], .%s⟩' % (self.seg_mode(mode), ', '.join('none' if f is None else 'some %d' % f for f in fs), t)
                    for (mode, fs), t in zip(m.elems, m.elem_types)]
        raise KeyError(sid)

    # ---------- the file ----------
    def blob_part(self):
        return blob_lines(self.data)

    # ---------- decode certificate: building blocks ----------
    def vec_cert(self, out, pfx, lname, lty, parser, c0, c1, end, count, items, sizes=None, deflists=True):
        """Decode fact for a vector at bytes [c0, end): its count at [c0, c1), then `items`,
        each ('eval', a, b, term) — decoded by kernel evaluation, in groups — or
        ('fact', a, b, term, fact) — decoded by an earlier fact.  Emits the list `lname`
        (in groups `lname.l<j>` and tails `lname.tl<j>` when it is long) and
        `theorem pfx.r : Reads file (vec parser) c0 end lname`.  `sizes` fixes the group
        sizes; with deflists=False the group lists exist already."""
        groups = []
        cur = None
        for it in items:
            if sizes is not None:
                fits = cur is not None and len(cur[1]) < sizes[len(groups) - 1]
            elif it[0] == 'eval':
                fits = (cur is not None and cur[0] == 'eval' and len(cur[1]) < GROUP_ITEMS
                        and it[2] - cur[1][0][1] <= GROUP_BYTES)
            else:
                fits = cur is not None and cur[0] == 'fact' and len(cur[1]) < GROUP_ITEMS
            if not fits:
                cur = (it[0], [])
                groups.append(cur)
            cur[1].append(it)
        if len(groups) <= 1 and (not groups or groups[0][0] == 'eval'):
            its = groups[0][1] if groups else []
            if sizes is not None and its:
                if deflists:
                    out.append('def %s.l0 : List (%s) := [%s]' % (lname, lty, ', '.join(it[3] for it in its)))
                out.append('def %s : List (%s) := %s.l0' % (lname, lty, lname))
            else:
                out.append('def %s : List (%s) := [%s]' % (lname, lty, ', '.join(it[3] for it in its)))
            out.append('theorem %s.r : Decode.Reads file (Decode.vec %s) %d %d %s := %s' % (
                pfx, parser, c0, end, lname, LEAF))
            return len(groups)
        res = []
        for j, (kind, its) in enumerate(groups):
            lj = '%s.l%d' % (lname, j)
            a, b = its[0][1], its[-1][2]
            if deflists:
                out.append('def %s : List (%s) := [%s]' % (lj, lty, ', '.join(it[3] for it in its)))
            stmt = 'theorem %s.g%d : Decode.Reads file (Decode.vecN %s %d) %d %d %s := ' % (
                pfx, j, parser, len(its), a, b, lj)
            if kind == 'eval':
                out.append(stmt + LEAF)
            else:
                proof = '(Decode.Reads.vecN_one %s)' % its[-1][4]
                for it in reversed(its[:-1]):
                    proof = '(Decode.Reads.vecN_cons %s %s)' % (it[4], proof)
                out.append(stmt + 'by kernel_exact ' + proof)
            res.append((len(its), a, b))
        self.vec_chain(out, pfx, lname, lty, parser, c0, c1, end, count, res)
        return len(groups)

    def vec_chain(self, out, pfx, lname, lty, parser, c0, c1, end, count, groups):
        """from the facts `pfx.g<j>` of the groups [(count, a, b)]: the list `lname` and
        `theorem pfx.r : Reads file (vec parser) c0 end lname`"""
        m = len(groups)
        cnt = 0
        for j in range(m - 1, -1, -1):
            cnt += groups[j][0]
            tl = lname if j == 0 else '%s.tl%d' % (lname, j)
            if j == m - 1:
                out.append('def %s : List (%s) := %s.l%d' % (tl, lty, lname, j))
                proof = '%s.g%d' % (pfx, j)
            else:
                out.append('def %s : List (%s) := %s.l%d ++ %s.tl%d' % (tl, lty, lname, j, lname, j + 1))
                proof = '(Decode.Reads.vecN_append %s.g%d %s.t%d)' % (pfx, j, pfx, j + 1)
            out.append('theorem %s.t%d : Decode.Reads file (Decode.vecN %s %d) %d %d %s := by kernel_exact %s'
                       % (pfx, j, parser, cnt, groups[j][1], end, tl, proof))
        out.append('theorem %s.r : Decode.Reads file (Decode.vec %s) %d %d %s := by kernel_exact (Decode.Reads.vec %s %s.t0)'
                   % (pfx, parser, c0, end, lname, leaf('Decode.u32', c0, c1, '%d' % count), pfx))

    def section_cert(self, out, sec):
        """decode fact `sec<id>.r` for the body of a non-custom section"""
        sid = sec['id']
        data = self.data
        m = self.m
        pfx = 'sec%d' % sid
        body, end = sec['body'], sec['end']
        if sid in (8, 12):
            out.append('theorem %s.r : Decode.Reads file Decode.u32 %d %d %d := %s' % (
                pfx, body, end, m.start if sid == 8 else m.data_count, LEAF))
            return
        parser, lty = SEC_PARSER[sid]
        lname = SEC_FIELD[sid]
        spans = sec['items']
        c1 = sec['count_end']
        if sid == 10 and self.fgroups:
            groups = [(i1 - i0, spans[i0][0], spans[i1 - 1][1]) for i0, i1 in self.fgroups]
            self.vec_chain(out, pfx, lname, lty, '(Decode.code %s)' % self.dc_term, body, c1, end, len(spans), groups)
            return
        sizes = None
        deflists = True
        if sid == 10:
            parser = '(Decode.code %s)' % self.dc_term
            items = []
        elif sid == 11:
            items = []
            for i, ((a, b), (mode, payload), di) in enumerate(zip(spans, m.datas, sec['data'])):
                term = '⟨%s, file.slx %d %d []⟩' % (self.seg_mode(mode), di['len_end'], b)
                if b - a <= GROUP_BYTES:
                    items.append(('eval', a, b, term))
                    continue
                d = 'd%d' % i
                out.append('theorem %s.r : Decode.Reads file Decode.data %d %d %s := by kernel_exact (Decode.Reads.data (b := %d) %s krfl%% krfl%%)'
                           % (d, a, b, term, b, leaf('Decode.dataHdr', a, di['len_end'],
                                                  '(%s, %d)' % (self.seg_mode(mode), len(payload)))))
                items.append(('fact', a, b, term, d + '.r'))
        elif sid == 9:
            terms = self.item_terms(9)
            items = []
            for i, ((a, b), (mode, fs), ei) in enumerate(zip(spans, m.elems, sec['elem'])):
                if ei is None or b - a <= GROUP_BYTES:
                    items.append(('eval', a, b, terms[i]))
                    continue
                e = 'e%d' % i
                r = wasmparse.R(data, ei['count_end'], b)
                sub = []
                for f in fs:
                    p0 = r.p
                    r.u()
                    sub.append(('eval', p0, r.p, 'some %d' % f))
                self.vec_cert(out, e + '.v', e + '.fs', 'Option Nat', 'Decode.funcIdxOpt',
                              ei['expr_end'], ei['count_end'], b, len(fs), sub)
                term = '⟨%s, %s.fs, .funcref⟩' % (self.seg_mode(mode), e)
                out.append('theorem %s.r : Decode.Reads file Decode.elem %d %d %s := by kernel_exact (Decode.Reads.elem_idx %s %s.v.r)'
                           % (e, a, b, term, leaf('Decode.elemHdr', a, ei['expr_end'], '(%s, false)' % self.seg_mode(mode)), e))
                items.append(('fact', a, b, term, e + '.r'))
        else:
            terms = self.item_terms(sid)
            items = [('eval', a, b, t) for (a, b), t in zip(spans, terms)]
            if sid == 3 and self.fgroups:
                sizes = [i1 - i0 for i0, i1 in self.fgroups]
                deflists = False
        self.vec_cert(out, pfx, lname, lty, parser, body, c1, end, len(spans), items, sizes, deflists)

    def group_part(self, j):
        """group `j` of the functions: its part of the function and code sections"""
        m = self.m
        nimp = m.n_imported_funcs
        i0, i1 = self.fgroups[j]
        fls = [self.lifters[i + nimp] for i in range(i0, i1)]
        spans = self.code_spans
        out = []
        out.append('def codes.l%d : List (List ValType × Instrs) := [%s]' % (
            j, ',\n    '.join('(%s, %s)' % (vt_list(fl.decl_locals), fl.body_name()) for fl in fls)))
        out.append('def funcTys.l%d : List Nat := %s' % (j, nat_list(fl.tidx for fl in fls)))
        out.append('def funcs.l%d : List Func := [%s]' % (
            j, ',\n    '.join('⟨%d, %s, %s⟩' % (fl.tidx, vt_list(fl.decl_locals), fl.body_name()) for fl in fls)))
        proof = '(Decode.Reads.vecN_one %s.code)' % fls[-1].F
        for fl in reversed(fls[:-1]):
            proof = '(Decode.Reads.vecN_cons %s.code %s)' % (fl.F, proof)
        out.append('theorem sec10.g%d : Decode.Reads file (Decode.vecN (Decode.code %s) %d) %d %d codes.l%d := by kernel_exact %s'
                   % (j, self.dc_term, i1 - i0, spans[i0][0], spans[i1 - 1][1], j, proof))
        out.append('theorem zip.g%d : Decode.zipFuncs funcTys.l%d codes.l%d = some funcs.l%d := by kernel_rfl\n' % (j, j, j, j))
        return out

    # ---- frame analysis: an effect for every function, checked by Lean (Wasm2Lean.Frame)
    def wasi_imports(self):
        """{function import index: name} for the imports that are functions of the WASI model"""
        out, i = {}, 0
        for mod, name, d in self.m.imports:
            if d[0] != 'func':
                continue
            if bytes(mod) == b'wasi_snapshot_preview1' and bytes(name).decode('utf8', 'replace') in WASI_FNS:
                out[i] = bytes(name).decode()
            i += 1
        return out

    def frame_effects(self, wasi=False):
        """The effect (top, wr, gr, gs, imp) of every function index, and of the table;
        `imp` is the bit mask of the imports the function may call.

        `wasi`: an import that is a function of WASI preview 1 is given the effect its
        interface contract allows (memory writes only if the function returns something
        through memory, no growth, no global) instead of "anything".

        Untrusted: Lean checks every body against the effect claimed here, so a wrong
        answer gives a rejected `fN.frame_ok`, never a wrong contract."""
        m = self.m
        nimp = m.n_imported_funcs
        n = nimp + len(m.funcs)
        BOT = (False, False, False, 0, 0)
        local = []
        for _, _, body in m.funcs:
            wr = gr = ind = False
            # the contracts assume that the table is private, where these instructions have no semantics:
            # whatever they said about such a function would be vacuous, so nothing is claimed
            tab = uses_tables(m, body)
            gs = 0
            calls = set()
            todo = [body]
            while todo:
                for ins in todo.pop():
                    op = ins[0]
                    if op in ('block', 'loop'):
                        todo.append(ins[2])
                    elif op == 'if':
                        todo.append(ins[2]); todo.append(ins[3])
                    elif op in ('store', 'memory.copy', 'memory.fill') or writes_memory(ins):
                        wr = True
                    elif op == 'memory.grow':
                        gr = True
                    elif op == 'global.set':
                        gs |= 1 << ins[1]
                    elif op == 'call':
                        calls.add(ins[1])
                    elif op == 'call_indirect':
                        ind = True
            local.append((wr, gr, gs, sorted(calls), ind, tab))
        wi = self.wasi_imports() if wasi else {}
        eff = [((False, wi[i] not in WASI_NOWRITE, False, 0, 1 << i) if i in wi else (True, False, False, 0, 1 << i))
               for i in range(nimp)] + [(True, False, False, 0, 0) if l[5] else (False, l[0], l[1], l[2], 0) for l in local]
        table = sorted(set(x for _, fs in m.elems for x in fs if x is not None and x < n))

        def join(a, b):
            if a[0] or b[0]:
                return (True, False, False, 0, a[4] | b[4])
            return (False, a[1] or b[1], a[2] or b[2], a[3] | b[3], a[4] | b[4])
        tsup = BOT
        changed = True
        while changed:
            changed = False
            t = BOT
            for g in table:
                t = join(t, eff[g])
            if t != tsup:
                tsup, changed = t, True
            for i, l in enumerate(local):
                e = eff[nimp + i]
                for g in l[3]:
                    if g < n:
                        e = join(e, eff[g])
                if l[4]:
                    e = join(e, tsup)
                if e != eff[nimp + i]:
                    eff[nimp + i], changed = e, True
        return eff, tsup

    def frame_parts(self):
        """Lean text of the frame analyses: (module level, per group, closing part).

        Always: the analysis that assumes nothing about the imports (`frame`, for every host
        whose table is private).  When the module imports functions of WASI preview 1: a
        second one under their interface contract (`wasi.frame`, for every host that
        satisfies `Wasi.Contract`)."""
        eff, tsup = self.frame_effects()
        if self.frame_tamper is not None:           # negative controls only
            eff, tsup = self.frame_tamper(eff, tsup)
        mod, groups, fin, self.frame_report = self.frame_emit(eff, tsup, False)
        self.frame_report['host'] = self.host_report(eff)
        if self.wasi_imports() and self.wasi_frames:
            eff2, tsup2 = self.frame_effects(wasi=True)
            if self.wasi_tamper is not None:        # negative controls only
                eff2, tsup2 = self.wasi_tamper(eff2, tsup2)
            m2, g2, f2, rep2 = self.frame_emit(eff2, tsup2, True)
            mod = mod + m2
            groups = [a + b for a, b in zip(groups, g2)]
            fin = fin + f2
            self.frame_report['wasi'] = rep2
        return mod, groups, fin

    def host_report(self, eff):
        """what every exported function may ask of the host: read off the import masks"""
        m = self.m
        nimp = m.n_imported_funcs
        names = []
        for mod, name, d in m.imports:
            if d[0] == 'func':
                names.append('%s.%s' % (bytes(mod).decode('utf8', 'replace'), bytes(name).decode('utf8', 'replace')))
        out = {}
        for name, kind, idx in m.exports:
            if kind != 0 or idx >= len(eff):
                continue
            mask = eff[idx][4]
            out[bytes(name).decode('utf8', 'replace')] = {
                'function': idx,
                'may_call': [names[i] for i in range(nimp) if mask >> i & 1],
                'never_calls': [names[i] for i in range(nimp) if not mask >> i & 1]}
        return {'imports': names, 'exports': out}

    def frame_emit(self, eff, tsup, wasi):
        m = self.m
        nimp = m.n_imported_funcs
        n = nimp + len(m.funcs)
        BOT = (False, False, False, 0, 0)
        E, T, FR = ('wasi.effs', 'wasi.tsup', 'wasi') if wasi else ('effs', 'tsup', 'frame')
        OK, FN, MAIN = ('wasi_ok', 'wasi_frame', 'wasi.frame') if wasi else ('frame_ok', 'frame', 'frame')
        names = {}

        def ename(e):
            if e not in names:
                names[e] = '%s.e%d' % (E, len(names))
            return names[e]
        runs = []                                   # (first index, effect)
        for i, e in enumerate(eff + [BOT]):         # indices past the last function: nothing
            if not runs or runs[-1][1] != e:
                runs.append((i, e))

        def tree(lo, hi):
            if hi - lo == 1:
                return '.leaf %s' % ename(runs[lo][1])
            mid = (lo + hi) // 2
            return '.node %d (%s) (%s)' % (runs[mid][0], tree(lo, mid), tree(mid, hi))
        body = tree(0, len(runs))
        tname = ename(tsup)
        if wasi:
            mod = ['/-! ### frame analysis under the interface contract of WASI preview 1 (see Wasm2Lean.WasiContract) -/']
        else:
            mod = ['/-! ### frame analysis: the effect of every function (checked below, see Wasm2Lean.Frame) -/']
        for e, nm in sorted(names.items(), key=lambda kv: int(kv[1][len(E) + 2:])):
            mod.append('def %s : Frame.Eff := ⟨%s, %s, %s, %d, %d⟩' % (
                nm, *('true' if x else 'false' for x in e[:3]), e[3], e[4]))
        mod.append('def %s.tree : Frame.ETree := %s' % (E, body))
        mod.append('def %s (i : Nat) : Frame.Eff := %s.tree.get i' % (E, E))
        mod.append('def %s : Frame.Eff := %s' % (T, tname))
        mod.append('theorem %s.table : Frame.checkTable %s %s elems = true := krfl%%' % (FR, E, T))
        if wasi:
            mod.append('theorem wasi.imports : Wasi.importsOK module wasi.effs %d = true := krfl%%\n' % nimp)
            hyp = '(hc : Wasi.Contract module host)'
            hostok = '(Wasi.Contract.hostOK hc wasi.effs (by kernel_exact wasi.imports))'
        else:
            mod.append('theorem frame.imports : Frame.importsTop effs %d = true := krfl%%\n' % nimp)
            hyp = '(hp : host.indirect = none)'
            hostok = '(Frame.hostOK_of_top module effs (by kernel_exact frame.imports) host hp)'
        groups = []
        for j, (i0, i1) in enumerate(self.fgroups):
            o = []
            fls = [self.lifters[i + nimp] for i in range(i0, i1)]
            for fl in fls:
                o.append('theorem %s.%s : Frame.checkFn %s %s (%s %d) %s = true := krfl%%' % (
                    fl.F, OK, E, T, E, fl.fidx, fl.body_name()))
            proof = '(Frame.CheckFrom.nil %s %s %d)' % (E, T, nimp + i1)
            for fl in reversed(fls):
                proof = '(Frame.CheckFrom.cons %d %s %s.%s %s)' % (fl.tidx, vt_list(fl.decl_locals), fl.F, OK, proof)
            o.append('theorem %s.g%d : Frame.CheckFrom %s %s %d funcs.l%d := by kernel_exact %s\n' % (
                FR, j, E, T, nimp + i0, j, proof))
            groups.append(o)
        ng = len(self.fgroups)
        if wasi:
            fin = ['/-! ### frame contracts for every host that satisfies the interface contract of WASI preview 1 -/']
        else:
            fin = ['/-! ### frame contracts -/']
        if ng == 0:
            fin.append('theorem %s.funcs : Frame.CheckFrom %s %s module.nImportedFuncs module.funcs := '
                       'by kernel_exact (Frame.CheckFrom.nil %s %s %d)' % (FR, E, T, E, T, nimp))
        for j in range(ng - 1, -1, -1):
            i0, i1 = self.fgroups[j]
            nm = '%s.funcs' % FR if j == 0 else '%s.t%d' % (FR, j)
            lst = 'funcs' if j == 0 else 'funcs.tl%d' % j
            start = 'module.nImportedFuncs' if j == 0 else '%d' % (nimp + i0)
            if j == ng - 1:
                proof = '%s.g%d' % (FR, j)
            else:
                proof = '(Frame.CheckFrom.append funcs.l%d funcs.tl%d %d %d %s.g%d krfl%% %s.t%d)' % (
                    j, j + 1, nimp + i0, nimp + i1, FR, j, FR, j + 1)
            fin.append('theorem %s : Frame.CheckFrom %s %s %s %s := by kernel_exact %s' % (
                nm, E, T, start, 'module.funcs' if j == 0 else lst, proof))
        fin.append('/-- Every invocation, at every fuel, leaves a store related to the initial one by the frame\n'
                   '    relation of the function\'s effect. -/')
        fin.append('theorem %s {σ : Type} (host : Host σ) %s (fuel f : Nat) (args : List Value) (st : Store σ) :\n'
                   '    Frame.FSat (%s f).R st (invoke host fuel module f args st) :=\n'
                   '  Frame.sound module %s %s %s.funcs %s.table host\n'
                   '    %s fuel f args st' % (MAIN, hyp, E, E, T, FR, FR, hostok))
        framed = sum(1 for e in eff[nimp:] if not e[0])
        # countFramed ranges over every function index: under the WASI contract the imports count too
        fin.append('theorem %s.count : Frame.countFramed %s %d = %d := krfl%%' % (
            FR, E, n, framed + sum(1 for e in eff[:nimp] if not e[0])))
        for i in range(nimp, n):
            e = eff[i]
            fin.append('theorem f%d.%s {σ : Type} (host : Host σ) %s (fuel : Nat) (args : List Value) (st : Store σ) :\n'
                       '    Frame.FSat (Frame.Eff.R %s) st (invoke host fuel module %d args st) :=\n'
                       '  Frame.sound_at module %s %s %s.funcs %s.table host\n'
                       '    %s %d %s krfl%% fuel args st' % (
                           i, FN, hyp, ename(e), i, E, T, FR, FR, hostok, i, ename(e)))
        fin.append('')
        kinds = {}
        for e in eff[nimp:]:
            k = 'top' if e[0] else ('pure' if not (e[1] or e[2] or e[3]) else
                                    '+'.join(x for x, on in (('writes', e[1]), ('grows', e[2]), ('globals', e[3])) if on))
            kinds[k] = kinds.get(k, 0) + 1
        rep = {'functions': n - nimp, 'framed': framed, 'kinds': kinds,
               'effects': {str(i): list(eff[i]) for i in range(nimp, n)},
               'table': list(tsup)}
        return mod, groups, fin, rep

    def func_slot(self, fidx):
        """where function `fidx` is found: (offset of its group in the list of defined functions,
        position in the group, the suffix of the list that starts at the group, the lemma)"""
        import bisect
        d = fidx - self.m.n_imported_funcs
        starts = getattr(self, '_gstarts', None)
        if starts is None or len(starts) != len(self.fgroups):
            starts = self._gstarts = [i0 for i0, _ in self.fgroups]
        j = bisect.bisect_right(starts, d) - 1
        i0 = self.fgroups[j][0]
        return (i0, d - i0, 'funcs' if j == 0 else 'funcs.tl%d' % j, 'funcs.at%d' % j)

    def func_slots(self):
        """`funcs.atJ : module.funcs.drop n = funcs.tlJ` for every group, each from the one before"""
        out = []
        for j, (i0, i1) in enumerate(self.fgroups):
            tl = 'funcs' if j == 0 else 'funcs.tl%d' % j
            if j == 0:
                out.append('theorem funcs.at0 : module.funcs.drop 0 = funcs := by kernel_rfl')
            else:
                p0, p1 = self.fgroups[j - 1]
                prev = 'funcs' if j == 1 else 'funcs.tl%d' % (j - 1)
                out.append('theorem funcs.at%d : module.funcs.drop %d = %s := by kernel_exact '
                           '(@drop_append_step Func module.funcs funcs.l%d %s %d funcs.at%d %d (by kernel_rfl))'
                           % (j, i0, tl, j - 1, tl, p0, j - 1, p1 - p0))
        return out

    def module_part(self):
        """module literal and its decode certificate"""
        m = self.m
        out = ['/-! ### the module and its decoding -/']
        secs = m.layout['sections']
        present = set(s['id'] for s in secs)
        for sec in secs:
            if sec['id'] != 0:
                self.section_cert(out, sec)
        for sid, (lname, lty) in zip((1, 2, 3, 4, 5, 6, 7, 9, 10, 11), LIST_NAMES):
            if sid not in present:
                out.append('def %s : List (%s) := []' % (lname, lty))
        # functions = function section zipped with code section
        ng = len(self.fgroups)
        if ng == 0:
            out.append('def funcs : List Func := []')
            out.append('theorem zip : Decode.zipFuncs funcTys codes = some funcs := by kernel_rfl')
        for j in range(ng - 1, -1, -1):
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
        out.extend(self.func_slots())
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
            start, body, end = sec['start'], sec['body'], sec['end']
            fuel = 1000000 - j
            if j + 1 < n:
                hn = 'chain%d' % (j + 1)
            else:
                hn = '(Decode.sections_end (F := file) %d %s raw%d)' % (fuel - 2, last_prev, nraw)
            if sid == 0:
                proof = ('(Decode.sections_custom (f := %d) (prev := %s) (raw := raw%d) (b := %d) %s krfl%% krfl%% krfl%% %s)'
                         % (fuel - 1, sec['prev'], sec['raw_in'], end,
                            leaf('Decode.custHdr', start, sec['name_end'], '(%d, %d)' % (end - body, sec['name_end'] - body)), hn))
            else:
                if sid == 10:
                    hb = '(Decode.sectionBody_codes (raw := raw%d) %s (by kernel_rfl) sec10.r)' % (sec['raw_in'], self.dc_term)
                else:
                    hb = '(Decode.sectionBody_%s (raw := raw%d) sec%d.r)' % (SEC_LEMMA[sid], sec['raw_in'], sid)
                proof = ('(Decode.sections_sec (f := %d) (prev := %s) (raw := raw%d) (raw\' := raw%d) (b := %d) '
                         '%s krfl%% krfl%% krfl%% krfl%% %s %s)') % (
                             fuel - 1, sec['prev'], sec['raw_in'], sec['raw_in'] + 1, end,
                             leaf('Decode.secHdr', start, body, '(%d, %d)' % (sid, end - body)), hb, hn)
            out.append('theorem chain%d : Decode.sections %d %s (file.sl %d file.len []) raw%d = some raw%d := by kernel_exact %s' % (
                j, fuel, sec['prev'], start, sec['raw_in'], nraw, proof))
        if n == 0:
            out.append('theorem chain0 : Decode.sections 1000000 0 (file.sl 8 file.len []) raw0 = some raw0 := '
                       'by kernel_exact (Decode.sections_end (F := file) 999999 0 raw0)')
        out.append('\n/-- The module literal is exactly what the decoder reads from the bytes of the file. -/')
        out.append('theorem decode_eq : decode bytes = some module := by kernel_exact '
                   '(decode_of (F := file) krfl% krfl% chain0 zip krfl%)\n')
        return out

    def entries(self):
        m = self.m
        out = []
        nimp = m.n_imported_funcs
        for f in range(nimp + len(m.funcs)):
            ps, rs = m.func_type(f)
            if not all(t in VALUES for t in list(ps) + list(rs)):
                continue
            nm = m.func_names.get(f)
            if nm:
                out.append('/-- wasm function %d: `%s` -/' % (f, nm.replace('-/', '- /')))
            out.append('def f%d %s : FRes σ :=\n  invoke host fuel module %d %s ⟨mem, %s, w⟩' % (
                f, self.entry_params(f, True), f,
                '[' + ', '.join('.%s a%d' % (t, i) for i, t in enumerate(ps)) + ']',
                '[' + ', '.join('.%s g%d' % (t, i) for i, t in enumerate(self.gtys)) + ']'))
        out.append('')
        return out

    OPTIONS = ['open Wasm2Lean', 'set_option maxRecDepth 1000000', 'set_option maxHeartbeats 0',
               'set_option linter.all false', 'set_option autoImplicit false']
    # code and module definitions are only reasoned about, never run: no compiled code
    NONCOMP = 'noncomputable section\n'

    def build(self, only=None):
        """lift everything; fills self.parts and self.report"""
        import hashlib
        m = self.m
        nimp = m.n_imported_funcs
        lifters = self.lifters = {}
        skipped = {}
        todo = []
        # groups of functions (units of the function and code sections); the equations of a
        # function find it through its group (`func_slot`), so they are needed before lifting
        codes = m.layout['codes']
        self.code_spans = [(c['start'], c['end']) for c in codes]
        size = [c['end'] - c['start'] for c in codes]
        self.fgroups = []
        i, n = 0, len(codes)
        while i < n:
            j, tot = i, 0
            while j < n and j - i < FUNC_GROUP and (j == i or tot + size[j] <= GROUP_CODE):
                tot += size[j]
                j += 1
            self.fgroups.append((i, j))
            i = j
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
        # batches of groups (files, when the module is written as several files)
        codes = m.layout['codes']
        size = [c['end'] - c['start'] for c in codes]
        self.batches = []
        cur, tot = [], 0
        for g, (i0, i1) in enumerate(self.fgroups):
            gs = sum(size[i0:i1])
            if cur and tot + gs > BATCH_CODE:
                self.batches.append(cur)
                cur, tot = [], 0
            cur.append(g)
            tot += gs
        if cur:
            self.batches.append(cur)
        code = {}
        for f, fl in lifters.items():
            code[f] = ['/-! ### function %d %s: code and its decoding -/' % (f, m.func_names.get(f, ''))] \
                + fl.code_defs() + fl.decode_defs() + ['']
        fn, fsplit = {}, {}
        neq = 0
        for f in todo:
            fl = lifters[f]
            o = ['/-! ### function %d %s -/' % (f, m.func_names.get(f, ''))]
            o.extend(fl.kdefs)
            o.extend(fl.ndefs)
            defs = list(o)
            o.extend(fl.lemmas)
            ths = [(re.match(r'theorem ([\w.]+)', t).group(1), t) for t in fl.lemmas]      # segment lemmas
            for nm, params, lhs, rhs, proof in fl.eqs:
                t = 'theorem %s %s :\n    %s =\n    %s := by %s' % (nm, params, lhs, rhs, proof)
                o.append(t)
                ths.append((nm, t))
                neq += 1
            o.append('')
            fn[f] = o
            fsplit[f] = (defs + [''], ths)
        self.parts = dict(
            banner=['/- generated by wasm2lean — do not edit',
                    '   source file : %d bytes, sha256 %s' % (len(self.orig), hashlib.sha256(self.orig).hexdigest()),
                    '   `bytes`     : %d bytes, sha256 %s%s -/' % (
                        len(self.data), hashlib.sha256(self.data).hexdigest(),
                        '  (source file with custom sections removed)' if self.stripped else '  (the source file)')],
            blob=self.blob_part(), code=code, group=[self.group_part(g) for g in range(len(self.fgroups))],
            module=self.module_part(), entries=self.entries(), fn=fn, fsplit=fsplit)
        fmod, fgroups, ffin = self.frame_parts()
        self.parts.update(frame_mod=fmod, frame_group=fgroups, frame_fin=ffin)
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
            'frame': self.frame_report,
        }

    def batch_code(self, k):
        """code and decode facts of the functions of batch `k`"""
        nimp = self.m.n_imported_funcs
        out = []
        for g in self.batches[k]:
            i0, i1 = self.fgroups[g]
            for i in range(i0, i1):
                out.extend(self.parts['code'][i + nimp])
            out.extend(self.parts['group'][g])
        return out

    def batch_fn(self, k):
        """node functions and equations of the functions of batch `k`"""
        nimp = self.m.n_imported_funcs
        out = []
        for g in self.batches[k]:
            i0, i1 = self.fgroups[g]
            for i in range(i0, i1):
                out.extend(self.parts['fn'].get(i + nimp, []))
            out.extend(self.parts['frame_group'][g])
        return out

    def batch_split(self, k):
        """batch `k` as (node functions, lemmas and frame contracts; [(name, text)] of its equations)"""
        nimp = self.m.n_imported_funcs
        defs, ths = [], []
        for g in self.batches[k]:
            i0, i1 = self.fgroups[g]
            for i in range(i0, i1):
                d, t = self.parts['fsplit'].get(i + nimp, ([], []))
                defs.extend(d)
                ths.extend(t)
            defs.extend(self.parts['frame_group'][g])
        return defs, ths

    def eq_chunks(self, ths):
        """the equations of a batch in files of at most EQ_FILE_BYTES, in order: [(theorems, set of
        earlier chunks whose equations the proofs use)].  The proof of a node's equation names its
        segment lemma (`fN.nK.seg`), which may sit in an earlier chunk."""
        chunks, cur, size = [], [], 0
        for nm, t in ths:
            if cur and size + len(t) > EQ_FILE_BYTES:
                chunks.append(cur)
                cur, size = [], 0
            cur.append((nm, t))
            size += len(t) + 1
        if cur:
            chunks.append(cur)
        where = {nm: j for j, ch in enumerate(chunks) for nm, _ in ch}
        out = []
        for j, ch in enumerate(chunks):
            deps = set()
            for _, t in ch:
                for tok in re.findall(r'[A-Za-z_][\w.]*', t):
                    d = where.get(tok)
                    if d is not None and d != j:
                        deps.add(d)
            assert all(d < j for d in deps), 'an equation uses a later one'
            out.append(([t for _, t in ch], deps))
        return out

    def lift(self, only=None):
        """returns the Lean source text of the whole module as one file; fills self.report"""
        self.build(only)
        P = self.parts
        out = list(P['banner']) + ['import Wasm2Lean'] + self.OPTIONS
        if len(self.data) > SEQUENTIAL_THRESHOLD:
            out.append('set_option Elab.async false')
        out.append('namespace %s\n' % self.name)
        out.extend(P['blob'])
        out.append(self.NONCOMP)
        for k in range(len(self.batches)):
            out.extend(self.batch_code(k))
        out.extend(P['module'])
        out.extend(P['frame_mod'])
        out.extend(P['entries'])
        for k in range(len(self.batches)):
            out.extend(self.batch_fn(k))
        out.extend(P['frame_fin'])
        out.append('end')
        out.append('end %s' % self.name)
        out.append('#w2l_audit %s' % self.name)
        return '\n'.join(out) + '\n'

    def lift_files(self, only=None):
        """The module as several Lean files that are checked in parallel.  Returns
        (files, levels): `files` maps a path relative to the output directory to its
        text; `levels` lists the paths in dependency order — the files of one level
        depend only on earlier levels.  The last file, `<Name>.lean`, imports everything
        and runs the axiom audit."""
        self.build(only)
        P = self.parts
        name = self.name
        files = {}

        def emit(mod, imports, body, banner=False):
            out = (list(P['banner']) if banner else []) + ['import Wasm2Lean'] + ['import %s.%s' % (name, i) for i in imports]
            out += self.OPTIONS + ['set_option Elab.async false', 'namespace %s\n' % name]
            if mod != 'Blob':
                out.append(self.NONCOMP)
            out += body
            if mod != 'Blob':
                out.append('end')
            out.append('end %s' % name)
            path = '%s/%s.lean' % (name, mod)
            files[path] = '\n'.join(out) + '\n'
            return path
        levels = [[emit('Blob', [], P['blob'])]]
        cmods = []
        level = []
        for k in range(len(self.batches)):
            level.append(emit('C%d' % k, ['Blob'], self.batch_code(k)))
            cmods.append('C%d' % k)
        if level:
            levels.append(level)
        levels.append([emit('Module', ['Blob'] + cmods, P['module'] + P['frame_mod'] + P['entries'])])
        fmods = []
        level = []
        deeper = {}                 # depth -> files of equations of one batch (`eq_chunks`)
        for k in range(len(self.batches)):
            body = self.batch_fn(k)
            if not body:
                continue
            if sum(len(x) + 1 for x in body) <= FN_FILE_BYTES:
                level.append(emit('F%d' % k, ['Module'], body))
                fmods.append('F%d' % k)
                continue
            defs, ths = self.batch_split(k)
            level.append(emit('F%d' % k, ['Module'], defs))
            fmods.append('F%d' % k)
            depth = {}
            for j, (texts, deps) in enumerate(self.eq_chunks(ths)):
                depth[j] = 1 + max([depth[d] for d in deps], default=0)
                mod = 'F%d_%d' % (k, j)
                deeper.setdefault(depth[j], []).append(
                    emit(mod, ['F%d' % k] + ['F%d_%d' % (k, d) for d in sorted(deps)], texts + ['']))
                fmods.append(mod)
        if level:
            levels.append(level)
        for d in sorted(deeper):
            levels.append(deeper[d])
        root = list(P['banner']) + ['import Wasm2Lean', 'import %s.Module' % name] + ['import %s.%s' % (name, f) for f in fmods]
        root += self.OPTIONS + ['set_option Elab.async false', 'namespace %s\n' % name, self.NONCOMP]
        root += P['frame_fin'] + ['end', 'end %s' % name, '#w2l_audit %s' % name]
        files['%s.lean' % name] = '\n'.join(root) + '\n'
        levels.append(['%s.lean' % name])
        self.report['files'] = len(files)
        return files, levels
