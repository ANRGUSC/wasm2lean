"""The machine on symbolic states, the same steps as `lean/Wasm2Lean/Sim/Step.lean`.

Stacks have their top first. A piece of code is a pair (instruction list, position). The
instruction lists are those of the parser, so identical objects are identical code.
"""
from collections import namedtuple
from . import terms as t

Fr = namedtuple('Fr', 'code stack ctls locals rts')
St = namedtuple('St', 'fr up mem gs w')
SSZ, lsz = t.SSZ, t.lsz


def bad(why):
    return ('bad', why)


def fop_of_opcode(op):
    R = ['eq', 'ne', 'lt', 'gt', 'le', 'ge']
    U = ['abs', 'neg', 'ceil', 'floor', 'trunc', 'nearest', 'sqrt']
    B = ['add', 'sub', 'mul', 'div', 'min', 'max', 'copysign']
    if 0x5B <= op <= 0x60:
        return ('rel', 'w32', R[op - 0x5B])
    if 0x61 <= op <= 0x66:
        return ('rel', 'w64', R[op - 0x61])
    for lo, w in ((0x8B, 'w32'), (0x99, 'w64')):
        if lo <= op < lo + 7:
            return ('un', w, U[op - lo])
        if lo + 7 <= op < lo + 14:
            return ('bin', w, B[op - lo - 7])
    if 0xA8 <= op <= 0xAB or 0xAE <= op <= 0xB1:
        k = op - 0xA8 if op <= 0xAB else op - 0xAE
        return ('trunc', 'w32' if op <= 0xAB else 'w64', 'w32' if k < 2 else 'w64', k % 2 == 0)
    if 0xB2 <= op <= 0xB5:
        k = op - 0xB2
        return ('convert', 'w32', 'w32' if k < 2 else 'w64', k % 2 == 0)
    if op == 0xB6:
        return ('demote',)
    if 0xB7 <= op <= 0xBA:
        k = op - 0xB7
        return ('convert', 'w64', 'w32' if k < 2 else 'w64', k % 2 == 0)
    if op == 0xBB:
        return ('promote',)
    return None


def farg(o):
    k = o[0]
    if k in ('rel', 'un', 'bin'):
        return 'f32' if o[1] == 'w32' else 'f64'
    if k in ('trunc', 'truncSat'):
        return 'f32' if o[2] == 'w32' else 'f64'
    if k == 'convert':
        return t.WTY[o[2]]
    return 'f64' if k == 'demote' else 'f32'


class Mod:
    """a parsed module with what the steps need"""

    def __init__(self, parsed, name=''):
        self.m, self.name = parsed, name
        self.nimp = parsed.n_imported_funcs
        self.gts = tuple(parsed.imported_global_types if hasattr(parsed, 'imported_global_types') else ()) + \
            tuple(g[0] for g in parsed.globals)
        self.path = {}
        for k, f in enumerate(parsed.funcs):
            self._paths(f[2], (k,))
        self.table = self._table()
        self.never = never(self)

    def _paths(self, code, p):
        self.path[id(code)] = p
        for i, ins in enumerate(code):
            if ins[0] in ('block', 'loop', 'if'):
                for arm, c in enumerate(ins[2:]):
                    self._paths(c, p + (i, arm))

    def _table(self):
        """contents of a static table 0, or None"""
        if any(d[0] == 'table' for _, _, d in self.m.imports):
            return None
        tab = {}
        for mode, fs in self.m.elems:
            if mode[0] == 'active':
                if mode[1] != 0 or len(mode[2]) != 1 or mode[2][0][0] != 'i32.const':
                    return None
                for k, f in enumerate(fs):
                    tab[mode[2][0][1] + k] = f
        return tab

    def ftype(self, f):
        if f < self.nimp:
            return self.m.types[self.m.imported_func_types[f]] if hasattr(self.m, 'imported_func_types') else \
                self.m.types[[d[1] for _, _, d in self.m.imports if d[0] == 'func'][f]]
        return self.m.types[self.m.funcs[f - self.nimp][0]]

    def block(self, bt):
        if bt[0] == 'empty':
            return 0, 0
        if bt[0] == 'val':
            return 0, 1
        p, r = self.m.types[bt[1]]
        return len(p), len(r)


PLAIN = {'nop', 'drop', 'select', 'local.get', 'local.set', 'local.tee', 'global.get', 'global.set', 'load', 'store',
         'i32.const', 'i64.const', 'f32.const', 'f64.const'}


def ends(m, code, G, r, N):
    """does the code never reach its end? The same function as `nrs` in Lean."""
    def to(l):
        return l < len(G) and G[l]
    for i in reversed(code):
        o = i[0]
        if o == 'unreachable':
            r = True
        elif o == 'block':
            r = ends(m, i[2], [r] + G, r, N)
        elif o == 'loop':
            r = ends(m, i[2], [True] + G, r, N)
        elif o == 'if':
            r = ends(m, i[2], [r] + G, r, N) and ends(m, i[3], [r] + G, r, N)
        elif o == 'br':
            r = to(i[1])
        elif o == 'br_if':
            r = r and to(i[1])
        elif o == 'call':
            r = i[1] >= m.nimp and (r or i[1] in N)
        else:
            r = r and (o in PLAIN or (o in ('ibinop', 'ieqz', 'irelop') and i[1] == 'w32'))
    return r


def never(m):
    """the functions that never return: panics, and what always ends in one"""
    N = set()
    while True:
        new = {m.nimp + k for k, f in enumerate(m.m.funcs) if m.nimp + k not in N and ends(m, f[2], [], False, N)}
        if not new:
            return N
        N |= new


def called(code, out):
    for i in code:
        if i[0] == 'call':
            out.add(i[1])
        elif i[0] in ('block', 'loop', 'if'):
            for c in i[2:]:
                called(c, out)
    return out


def support(m, fs):
    """the given functions that never return, with those that the check of each one uses"""
    out, todo = set(), list(fs)
    while todo:
        f = todo.pop()
        if f not in out:
            out.add(f)
            todo += called(m.m.funcs[f - m.nimp][2], set()) & m.never
    return sorted(out)


ZERO = {'i32': lambda: t.cst('w32', 0), 'i64': lambda: t.cst('w64', 0),
        'f32': lambda: t.leaf(('cf32',), 0), 'f64': lambda: t.leaf(('cf64',), 0)}


def types_ok(vs, ts):
    return len(vs) == len(ts) and all(t.ty(v) == T for v, T in zip(vs, ts))


def ret(m, vs, mem, gs, w, rts, up):
    if not up:
        return ('ok', vs, mem, gs, w)
    if not types_ok(vs, rts) or not types_ok(gs, m.gts):
        return bad('types at a return')
    c = up[0]
    return ('next', St(c._replace(stack=vs[::-1] + c.stack), up[1:], mem, gs, w))


def branch(m, stk, ls, mem, gs, w, rts, up, l, cs):
    if l < len(cs):
        c, rest = cs[l], cs[l + 1:]
        if c[0] == 'blk':
            return ('next', St(Fr(c[3], stk[:c[1]] + c[2], rest, ls, rts), up, mem, gs, w))
        return ('next', St(Fr(c[4], stk[:c[1]], cs[l:], ls, rts), up, mem, gs, w))
    if l > len(cs):
        return bad('branch')
    return ret(m, stk[:len(rts)][::-1], mem, gs, w, rts, up)


def enter(m, f, code, stk, cs, ls, rts, up, mem, gs, w):
    p, r = m.ftype(f)
    fn = m.m.funcs[f - m.nimp]
    if any(x not in ZERO for x in fn[1]):
        return bad('local type')
    n = len(p)
    locs = stk[:n][::-1] + tuple(ZERO[x]() for x in fn[1])
    return ('next', St(Fr((fn[2], 0), (), (), locs, tuple(r)), (Fr(code, stk[n:], cs, ls, rts),) + up, mem, gs, w))


def step(m, priv, s):
    (code, pc), stk, cs, ls, rts = s.fr
    up, mem, gs, w = s.up, s.mem, s.gs, s.w
    if pc >= len(code):
        if not cs:
            return ret(m, stk[:len(rts)][::-1], mem, gs, w, rts, up)
        c = cs[0]
        if c[0] == 'blk':
            return ('next', St(Fr(c[3], stk[:c[1]] + c[2], cs[1:], ls, rts), up, mem, gs, w))
        return ('next', St(Fr(c[5], stk[:c[2]] + c[3], cs[1:], ls, rts), up, mem, gs, w))
    i, rest = code[pc], (code, pc + 1)
    o = i[0]

    def k(stk, ls=ls, mem=mem, gs=gs):
        return ('next', St(Fr(rest, stk, cs, ls, rts), up, mem, gs, w))
    trap = ('trap', mem, gs, w)

    def br(l, stk):
        return branch(m, stk, ls, mem, gs, w, rts, up, l, cs)

    def is_(x, T):
        return t.ty(x) == T
    if o == 'block':
        p, r = m.block(i[1])
        return ('next', St(Fr((i[2], 0), stk[:p], (('blk', r, stk[p:], rest),) + cs, ls, rts), up, mem, gs, w))
    if o == 'loop':
        p, r = m.block(i[1])
        b = (i[2], 0)
        return ('next', St(Fr(b, stk[:p], (('lp', p, r, stk[p:], b, rest),) + cs, ls, rts), up, mem, gs, w))
    if o == 'if':
        p, r = m.block(i[1])
        v, stk = stk[0], stk[1:]

        def go(b):
            return ('next', St(Fr((b, 0), stk[:p], (('blk', r, stk[p:], rest),) + cs, ls, rts), up, mem, gs, w))
        return ('fork', t.nz(v), go(i[2]), go(i[3]))
    if o == 'call':
        if i[1] < m.nimp:
            return bad('import')
        return enter(m, i[1], rest, stk, cs, ls, rts, up, mem, gs, w)
    if o == 'call_indirect':
        n = t.num('w32', stk[0])
        if n is None:
            return bad('call_indirect at an unknown index')
        if not priv or i[2] != 0 or m.table is None:
            return bad('table')
        f = m.table.get(n)
        if f is None or m.ftype(f) != m.m.types[i[1]]:
            return trap
        if f < m.nimp:
            return bad('import')
        return enter(m, f, rest, stk[1:], cs, ls, rts, up, mem, gs, w)
    if o == 'unreachable':
        return trap
    if o == 'nop':
        return k(stk)
    if o == 'br':
        return br(i[1], stk)
    if o == 'br_if':
        return ('fork', t.nz(stk[0]), br(i[1], stk[1:]), k(stk[1:]))
    if o == 'br_table':
        r = br(i[2], stk[1:])
        for j in range(len(i[1]) - 1, -1, -1):
            r = ('fork', t.eq('w32', stk[0], t.cst('w32', j)), br(i[1][j], stk[1:]), r)
        return r
    if o == 'return':
        return ret(m, stk[:len(rts)][::-1], mem, gs, w, rts, up)
    if o == 'drop':
        return k(stk[1:])
    if o == 'select':
        c, b, a = stk[:3]
        if t.ty(a) is None or t.ty(a) != t.ty(b):
            return bad('select')
        return k((t.sel(c, a, b),) + stk[3:])
    if o == 'local.get':
        return k((ls[i[1]],) + stk)
    if o == 'local.set':
        return k(stk[1:], ls[:i[1]] + stk[:1] + ls[i[1] + 1:])
    if o == 'local.tee':
        return k(stk, ls[:i[1]] + stk[:1] + ls[i[1] + 1:])
    if o == 'global.get':
        return k((gs[i[1]],) + stk)
    if o == 'global.set':
        return k(stk[1:], gs=gs[:i[1]] + stk[:1] + gs[i[1] + 1:])
    if o == 'load':
        op, off, a = i[1], i[3], stk[0]
        return ('fork', t.inb(mem, a, off + lsz(op)), k((t.load(op, off, a, mem),) + stk[1:]), trap)
    if o == 'store':
        op, off, v, a = i[1], i[3], stk[0], stk[1]
        if not is_(v, op.split('_')[0]):
            return bad('store')
        return ('fork', t.inb(mem, a, off + SSZ[op]), k(stk[2:], mem=t.store(op, off, mem, a, v)), trap)
    if o == 'memory.size':
        return k((t.msz(mem),) + stk)
    if o == 'memory.grow':
        n = stk[0]
        return ('fork', t.grok(mem, n), k((t.msz(mem),) + stk[1:], mem=t.node(('grow',), 0, mem, n)),
                k((t.cst('w32', 0xFFFFFFFF),) + stk[1:]))
    if o == 'memory.copy':
        n, x, d = stk[:3]
        return ('fork', t.inbn(mem, x, n), ('fork', t.inbn(mem, d, n),
                k(stk[3:], mem=t.node(('copy',), 0, mem, d, t.node(('pair',), 0, x, n))), trap), trap)
    if o == 'memory.fill':
        n, v, d = stk[:3]
        return ('fork', t.inbn(mem, d, n), k(stk[3:], mem=t.node(('fill',), 0, mem, d, t.node(('pair',), 0, v, n))), trap)
    if o == 'i32.const':
        return k((t.cst('w32', i[1]),) + stk)
    if o == 'i64.const':
        return k((t.cst('w64', i[1]),) + stk)
    if o == 'f32.const':
        return k((t.leaf(('cf32',), i[1]),) + stk)
    if o == 'f64.const':
        return k((t.leaf(('cf64',), i[1]),) + stk)
    if o == 'iunop':
        return k((t.unop(i[1], i[2], stk[0]),) + stk[1:])
    if o == 'ibinop':
        wd, op, b, a = i[1], i[2], stk[0], stk[1]
        r = k((t.binop(wd, op, a, b),) + stk[2:])
        if op == 'divS':
            r = ('fork', t.ovf(wd, a, b), trap, r)
        if op[:3] in ('div', 'rem'):
            r = ('fork', t.Not(t.eqz(wd, b)), r, trap)
        return r
    if o == 'ieqz':
        return k((t.eqz(i[1], stk[0]),) + stk[1:])
    if o == 'irelop':
        return k((t.rel(i[1], i[2], stk[1], stk[0]),) + stk[2:])
    if o == 'cvt':
        return k((t.cvt(i[1], stk[0]),) + stk[1:])
    if o == 'fnum' or (o == 'other' and i[1] == 0xFC and i[2] < 8):
        f = fop_of_opcode(i[1]) if o == 'fnum' else \
            ('truncSat', 'w32' if i[2] < 4 else 'w64', 'w32' if i[2] % 4 < 2 else 'w64', i[2] % 2 == 0)
        if f is None:
            return bad('float')
        if f[0] in ('rel', 'bin'):
            return k((t.node(('f2', f), 0, stk[1], stk[0]),) + stk[2:])
        r = k((t.node(('f1', f), 0, stk[0]),) + stk[1:])
        return ('fork', t.node(('fdom', f), 0, stk[0]), r, trap) if f[0] == 'trunc' else r
    return bad(str(o))


def via_inb(u, b, x):
    if u.h == ('inb',) == x.h and u.kids[0] is x.kids[0]:
        k, k2, a, a2 = u.n, x.n, u.kids[1], x.kids[1]
        if a is a2:
            if b and k2 <= k:
                return True
            if not b and k <= k2:
                return False
        else:
            c, c2 = t.num('w32', a), t.num('w32', a2)
            if c is not None and c2 is not None and b and c2 + k2 <= c + k:
                return True
    if u.h == x.h and u.h[0] == 'rel' and u.h[2] == 'eq' and u.kids[1] is x.kids[1] and t.num(u.h[1], u.kids[1]) == 0:
        w = u.h[1]
        d = t.num(w, t.sub(w, u.kids[0], x.kids[0]))
        if d is None:
            d = t.num(w, t.add(w, u.kids[0], x.kids[0]))
        if d is not None and (b or d == 0):
            return b and d == 0
    if u.h == x.h and u.h[0] == 'rel' and u.h[2] == 'ltU' and u.kids[0] is x.kids[0]:
        k, j = t.num(u.h[1], u.kids[1]), t.num(u.h[1], x.kids[1])
        if k is not None and j is not None and max(k, j) < 1 << t.BITS[u.h[1]] and (k <= j if b else j <= k):
            return b
    if not b and u.h[0] == 'rel' and u.h[2] in ('ltU', 'ltS') and x.h == ('rel', u.h[1], 'eq') and t.num(u.h[1], x.kids[1]) == 0:
        w, k = u.h[1], t.num(u.h[1], u.kids[1])
        if k is not None:
            for d in (t.sub(w, u.kids[0], x.kids[0]), t.add(w, u.kids[0], x.kids[0])):
                j = t.num(w, d)
                if j is not None and (j < k if u.h[2] == 'ltU' else t.signed(w, j) < t.signed(w, k)):
                    return False
    return None


def known(F, x):
    n = t.num('w32', x)
    if n is not None:
        return n != 0
    if x.h == ('not',):
        r = look(F, x.kids[0])
        return None if r is None else not r
    return look(F, x)


def look(F, x):
    r = look1(F, x)
    if r is None and x.h[0] == 'rel' and x.h[2] == 'ltU':
        # below a small constant: compare with each value
        w, k = x.h[1], t.num(x.h[1], x.kids[1])
        if k is not None and 1 < k <= 16:
            for j in range(k):
                q = t.eq(w, x.kids[0], t.cst(w, j))
                if q.h[0] == 'con' or look1(F, q) is not False:
                    break
            else:
                return False
    if r is None and x.h[0] == 'rel' and x.h[2] == 'eq' and t.num(x.h[1], x.kids[1]) == 0:
        r = only(F, x)
    if r is None and x.h[0] == 'rel' and x.h[2] in ('ltU', 'ltS'):
        r = chain(F, x)
    return r


def known1(F, x):
    n = t.num('w32', x)
    if n is not None:
        return n != 0
    if x.h == ('not',):
        r = look1(F, x.kids[0])
        return None if r is None else not r
    return look1(F, x)


def eq1(F, w, a, b):
    r = known1(F, t.eqz(w, t.sub(w, a, b)))
    return known1(F, t.eqz(w, t.sub(w, b, a))) if r is None else r


CHAIN = 16


def chain(F, x):
    """a < b by a - k < b and b not among a, a - 1, …; and the same for its negation"""
    (_, w, op), (a, b, _) = x.h, x.kids
    e = eq1(F, w, a, b)
    if e:
        return False
    one = t.cst(w, 1)
    if e is False:
        y = a
        for _ in range(CHAIN):
            y = t.sub(w, y, one)
            if known1(F, t.rel(w, op, y, b)):
                return True
            if eq1(F, w, y, b) is not False:
                break
    y = b
    for _ in range(CHAIN):
        y = t.sub(w, y, one)
        if eq1(F, w, a, y) is not False:
            break
        if known1(F, t.rel(w, op, a, y)) is False:
            return False
    if op == 'ltU':
        y = t.add(w, a, one)
        if known1(F, t.eqz(w, y)) is False and known1(F, t.rel(w, op, y, b)):
            return True
    return None


def only(F, x):
    """is `x` (y = j) the one case left of y < k?"""
    w = x.h[1]
    for u, b in F:
        if b and u.h == ('rel', w, 'ltU'):
            k = t.num(w, u.kids[1])
            if k is None or not 0 < k <= 16:
                continue
            cs = [t.eq(w, u.kids[0], t.cst(w, j)) for j in range(k)]
            if x in cs and all(c is x or look1(F, c) is False for c in cs):
                return True
    return None


def look1(F, x):
    for u, b in F:
        if u is x:
            return b
        r = via_inb(u, b, x)
        if r is not None:
            return r
    return None


def absurd(F):
    """is some y < k known while every value below k is excluded?"""
    for u, b in F:
        if b and u.h[0] == 'rel' and u.h[2] == 'ltU':
            w, k = u.h[1], t.num(u.h[1], u.kids[1])
            if k is not None and 1 < k <= 16 and all(known1(F, t.eq(w, u.kids[0], t.cst(w, j))) is False for j in range(k)):
                return True
    return False


def assume(x, b, F):
    return ((x.kids[0], not b) if x.h == ('not',) else (x, b),) + F


def reduce(F, x):
    while x[0] == 'fork':
        b = known(F, x[1])
        if b is None:
            return x
        x = x[2] if b else x[3]
    return x
