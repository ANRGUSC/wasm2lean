"""Certificates of `Sim/Stack.lean`: both builds may have a stack frame, and may call each other's partners.

The memory of each build is a term `os K m f s`: the bytes of `f` in the stack, those of `m` elsewhere.
`m` is one term for both builds. A load or store at a constant distance below `s`, the stack pointer of the running
function at its entry, works on `f`, every other one on `m`. The theorem assumes that the second kind stays out of the
stack; the accesses of the first kind are listed by their place in the code. Untrusted.
"""
from . import terms as t
from . import step as S
from . import search as X
from .frames import FrameProver, Relayout, W, of_stack, reaches, widen
from .search import Fail, Budget

BB = 1 << 20
TOP32 = 1 << 32


def top():
    return t.node(('top',), 0, t.nil())


def huge(m):
    return t.inb(m, t.cst(W, 0), TOP32 + 1)


def nrm(F, m, a, off, sz):
    """the same address, written with the lowest base for which the facts say that the access is in range"""
    m0, need, b, c = t.base(m), off + sz, a, 0
    if S.known(F, huge(m)) is not False:
        return t.place(a, off)
    for u, v in F:
        if v and u.h == ('inb',) and u.kids[0] is m0:
            d = t.num(W, t.sub(W, a, u.kids[1]))
            if d is not None and c < d and d + need <= u.n:
                b, c = u.kids[1], d
    return t.place(b, off + c)


def less(a, off, b, n):
    """an order of addresses: by their constants"""
    def c(x):
        while t.is_sum(W, x):
            x = x.kids[1]
        return t.num(W, x) or 0
    return c(a) + off < c(b) + n


def insert(op, off, a, v, m):
    """store, with stores that cannot meet in one order, and none twice to the same place"""
    if m.h[0] == 'sto':
        f, b, u = m.kids
        if m.h[1] == op and b is a and m.n == off:
            return t.node(m.h, off, f, a, t.cut(op, v))
        if t.apart(a, off, t.SSZ[op], b, m.n, t.SSZ[m.h[1]]) and less(a, off, b, m.n):
            return t.node(m.h, m.n, insert(op, off, a, v, f), b, u)
    return t.node(('sto', op), off, m, a, t.cut(op, v))


def listed(l):
    z = t.nil()
    for x in reversed(l):
        z = t.node(('cons',), 0, x, z)
    return z


def put(l, i, x):
    return tuple(x if j == i else y for j, y in enumerate(l))


class StackProver(FrameProver):
    def __init__(self, A, B, mode, seconds, lay, K, dbg=False):
        X.Prover.__init__(self, A, B, mode, seconds)
        self.lay, self.K, self.dbg, self.eqs, self.gone = lay, K, dbg, True, set()
        self.own, self.others, self.rb, self.new, self.spi = [set(), set()], [set(), set()], False, [], 0
        z = t.cst(W, 0)
        if not A.gts or A.gts[0] != 'i32':
            raise Fail('no stack pointer')
        ia, ib = (tuple(X.constant(T, i) for T, _, i in M.m.globals) for M in (A, B))
        if mode == 'any':
            self.spj, self.sa = 0, t.leaf(('var', 'i32'), 1190)
            self.ga = self.gb = put(self.ga, 0, z)
            self.ea = self.eb = self.ga
        else:
            if None in ia + ib:
                raise Fail('initial globals are not constants')
            self.sa = ia[0]
            self.spj = 0 if ib and ib[0] is ia[0] else 999
            self.ga, self.gb = put(self.ga, 0, z), put(self.gb, self.spj, z)
            if self.spj:            # the second build has another stack pointer, or none, and must not move it
                self.gb = put(self.gb, 0, ib[0] if ib else None)
            self.ea, self.eb = put(ia, 0, z), put(ib, self.spj, z)
            if any(v.h[0] == 'var' and ia[i] is not ib[i] for i, v in enumerate(self.gb)):
                raise Fail('different initial globals')
        self.ia, self.ib = ia, ib

    # ---- entries

    def entry_facts(self):
        m, a = (t.leaf(('vmem',), n) for n in (1000, 1002))
        F = ((t.inb(m, t.cst(W, 0), self.min), True),) if self.min else ()
        return ((huge(m), False), (t.inb(m, top(), 0), True), (t.inb(a, top(), 0), True)) + F

    def enter(self, M, f, gs, i, s, lay, base):
        x = X.Prover.start(self, M, f, put(gs, i, s))
        g, a = base, t.sub(W, s, t.cst(W, self.K))
        for op, d in reversed(lay):
            lop = op + 'u' if '_' in op else op
            g = t.store(op, self.K - d, g, a, t.skip(lop, self.K - d, a, base))
        return x._replace(mem=t.node(('os',), self.K, x.mem, g, s))

    def run_pair(self, p):
        root = p == 'R'
        f, g = self.root if root else p
        if self.A.ftype(f) != self.B.ftype(g):
            raise Fail('types')
        sa, sb = (self.sa, self.sa) if root else (t.leaf(('var', 'i32'), 1190 + i) for i in (0, 1))
        ea, eb = (self.ea, self.eb) if root else (self.ga, self.gb)
        a = self.enter(self.A, f, ea, 0, sa, self.lay[0], t.leaf(('vmem',), 1002))
        b = self.enter(self.B, g, eb, self.spj, sb, self.lay[1], t.leaf(('vmem',), 1000))
        self.home = None
        return self.explore(self.entry_facts(), ('next', a), ('next', b), (0, 0), (0, 0))

    def prove(self, f, g):
        self.root = f, g
        self.cuts, self.todo, self.pairs, self.need = {}, [], {}, ['R']
        for _ in range(6):
            self.settle_all()
            order = ['R'] + [p for p in self.pairs if p != 'R']
            self.pair_index = {p: i - 1 for i, p in enumerate(order)}
            live = list(self.cuts.values())
            for i, c in enumerate(live):
                c.index = i
            self.own, self.others = [set(), set()], [set(), set()]
            for p in order:
                self.pairs[p] = self.run_pair(p)
            for c in live:
                c.script = self.run_cut(c)
            self.need = [p for p in self.need if p not in self.pairs]
            if not self.need and not self.todo:
                if self.own[0] & self.others[0] or self.own[1] & self.others[1]:
                    raise Fail('one place addresses the frame and the program')
                return order, live
        raise Fail('unstable')

    def begin(self, c):
        F, y = self.step_b(c.facts, c.b)
        return F, self.step_a(F, c.a), y

    def always(self, c):
        return [(huge(c.a.mem), False)] + [(t.inb(k, top(), 0), True) for k in dict.fromkeys((c.a.mem.kids[0], c.a.mem.kids[1], c.b.mem.kids[1]))]

    # ---- steps

    def slot(self, a, off, sz, s):
        n = t.num(W, t.sub(W, a, s))
        if n is None or n < TOP32 - 8192 or off + sz > TOP32 - n:
            return None
        if TOP32 - n > self.K:
            raise Relayout('depth', TOP32 - n)
        return TOP32 - n - off

    def access(self, F, s, side):
        """a load or store: the facts after it, and the outcome"""
        code, pc = s.fr.code
        i, (m, f, sp), stk = code[pc], s.mem.kids, s.fr.stack
        op, off, store = i[1], i[3], i[0] == 'store'
        a, sz = stk[1] if store else stk[0], t.SSZ[op] if store else t.lsz(op)
        d = self.slot(a, off, sz, sp)
        site = off, len(code) - pc - 1

        def go(stk, m, f):
            return ('next', s._replace(fr=s.fr._replace(code=(code, pc + 1), stack=stk), mem=t.node(('os',), self.K, m, f, sp)))
        if d is not None:
            self.own[side].add(site)
            fp = t.sub(W, sp, t.cst(W, self.K))
            if store:
                return F, go(stk[2:], m, self.fill(side, op, d, f, fp, stk[0]))
            return F, go((t.load(op, self.K - d, fp, f),) + stk[1:], m, f)
        # the theorem assumes that this place stays out of the stack: refuse what no run can meet
        r, calls = reaches(a, off, sz, sp, self.K), len(self.pairs) > 1
        if r or r is None and (self.K or calls) and of_stack(a, sp, self.K + 4096 * calls):
            raise Fail('the program uses an address in the frame')
        b, o = nrm(F, m, a, off, sz)
        r = go(stk[2:], insert(op, o, b, stk[0], m), f) if store else go((t.load(op, o, b, m),) + stk[1:], m, f)
        self.others[side].add(site)
        return F, ('fork', t.inb(m, b, o + sz), r, ('trap', s.mem, s.gs, s.w))

    def fill(self, side, op, d, f, fp, v):
        n = len(self.lay[side])
        keep, self.lay = self.lay, self.lay[side]
        old, self.new = self.new, []
        try:
            return self.put(op, d, f, fp, v)
        finally:
            new, self.new, self.lay = self.new, old, keep
            self.new += [(side, op, d) for op, d in new]
            del n

    def one(self, F, s, side):
        code, pc = s.fr.code
        if pc < len(code):
            o = code[pc][0]
            if o in ('load', 'store') and s.mem.h == ('os',):
                return self.access(F, s, side)
            if o in ('memory.fill', 'memory.copy', 'memory.grow'):
                raise Fail(o)
            if o == 'call_indirect' and (self.B if side else self.A).nimp:
                raise Fail('table')
        return F, S.step(self.B if side else self.A, self.priv, s)

    def step_a(self, F, s):
        return self.one(F, s, 0)[1]

    def step_b(self, F, s):
        return self.one(F, s, 1)

    def head_a(self, F, s):
        return S.step(self.A, self.priv, s)

    def settle2(self, F, x, side):
        n, M, rec = 0, *((self.A, self.recA) if side == 'a' else (self.B, self.recB))
        while True:
            x = S.reduce(F, x)
            if x[0] == 'bad':
                raise Fail(x[1])
            if x[0] != 'next' or X.at_loop(x[1]):
                return n, F, x
            f = X.callee(x[1])
            if f is not None:
                if self.dbg and f in M.never:
                    return n, F, x
                if f < M.nimp or len(x[1].up) > 12:
                    raise Fail('recursive call without a partner')
                if f in rec:
                    return n, F, x
            F, x = self.one(F, x[1], int(side == 'b'))
            n += 1
            self.left -= 1
            if self.left < 0 or (n % 64 == 0 and X.time.time() > self.deadline):
                raise Budget('budget')

    # ---- matched calls

    def rebase(self, p0, s, b, f):
        if f.h[0] != 'sto':
            return b
        r = self.rebase(p0, s, b, f.kids[0])
        d = self.slot(f.kids[1], f.n, t.SSZ[f.h[1]], s)
        if d is None:
            raise Fail('slot')
        p = self.K - d
        if p0 <= p:
            return t.node(f.h, f.n, r, *f.kids[1:])
        if p + t.SSZ[f.h[1]] <= p0:
            return r
        raise Fail('slot below the stack pointer at a call')

    def meet(self, F, a, b, f, g, sa, sb):
        A, B = self.A, self.B
        if A.ftype(f) != B.ftype(g):
            return None
        p, r = A.ftype(f)
        n, z = len(p), t.cst(W, 0)
        as_, bs = a.fr.stack[:n][::-1], b.fr.stack[:n][::-1]
        (m, j, s), (m2, j2, s2) = a.mem.kids, b.mem.kids
        if as_ != bs or m is not m2 or a.w is not b.w or not self.same_globals(put(a.gs, 0, z), put(b.gs, self.spj, z)):
            return None
        if self.min and not S.known(F, t.inb(m, z, self.min)):
            return None
        if any(of_stack(x, s, self.K + 4096) for x in as_ if t.ty(x) == 'i32'):
            return None         # the callee would use the frame as memory of the program
        sp, tp = a.gs[0], b.gs[self.spj] if self.spj < len(b.gs) else s2
        d, d2 = t.num(W, t.sub(W, s, sp)), t.num(W, t.sub(W, s2, tp))
        if d is None or d2 is None or d > 8192 or d2 > 8192:
            raise Fail('stack pointer at a call')
        if max(d, d2) > self.K:
            raise Relayout('depth', max(d, d2))
        self.rb |= d2 != 0
        ca, cb = (t.node(('call',), k, listed(as_), t.node(('pair',), 0, x.mem, listed(x.gs)), x.w) for k, x in ((f, a), (g + BB, b)))
        ma, mb, w = (t.node((h,), 0, c) for h, c in (('rmem', ca), ('rmem', cb), ('rworld', ca)))
        r1, r2 = self.rebase(self.K - d, s, ma, j), self.rebase(self.K - d2, s2, mb, j2)
        vs, th = tuple(t.node(('rval', T), i, ca) for i, T in enumerate(r)), {}
        for i, v in enumerate(self.ga):
            if v.h[0] == 'var':
                th.setdefault(v.n, t.node(('rglob', v.h[1]), i, ca))

        def after(x, tmpl, i, y, mem):
            code, pc = x.fr.code
            fr = x.fr._replace(code=(code, pc + 1), stack=vs[::-1] + x.fr.stack[n:])
            return ('next', S.St(fr, x.up, mem, put(tuple(t.inst(th, v, {}) for v in tmpl), i, y), w))
        if self.pairs.get((f, g), 0) == 0:
            self.need.append((f, g))
        F = ((huge(ma), False), (t.inb(ma, top(), 0), True), (t.inb(mb, top(), 0), True)) + F
        q = self.explore(F, after(a, self.ga, 0, sp, t.node(('os',), self.K, ma, r1, s)),
                         after(b, self.gb, self.spj, tp, t.node(('os',), self.K, ma, r2, s2)), sa, sb)
        return ('call', (f, g), q)

    def active(self, M, x, f):
        return sum(M.path[id(u.code[0])][0] == f - M.nimp for u in (x.fr,) + x.up)

    # ---- the walk

    def explore(self, F, x, y, sa, sb):
        if X.time.time() > self.deadline:
            raise Budget('budget')
        for z, b in F:
            e = X.solve(z, b, True) if b and z.h[0] == 'rel' and z.h[2] == 'eq' else None
            if e and e[0].h[0] == 'var' and any(X.within(e[0], v) for s in (x, y) for v in X.terms_of(s)):
                memo = {}
                G = [(t.repl(*e, u, memo), c) for u, c in F]
                if any(u.h[0] == 'con' and (u.n != 0) != c for u, c in G):
                    return ('eq', *e, ('abs',))
                G = tuple(f for u, c in G if u.h[0] != 'con' for f in S.assume(u, c, ()))
                return ('eq', *e, self.explore(G, X.substitute(x, e, memo), X.substitute(y, e, memo), sa, sb))
        n, F, y = self.settle2(F, y, 'b')
        if n:
            return ('b', n, self.explore(F, x, y, sa, sb))
        x = S.reduce(F, x)
        if self.dbg and x[0] == 'trap':
            return ('tr',)
        if self.panics(self.A, x):
            self.gone.add(X.callee(x[1]))
            return ('nr',)
        e = self.high(F, x, y)
        if e:
            memo = {}
            return ('eq', *e, self.explore(F, X.substitute(x, e, memo), X.substitute(y, e, memo), sa, sb))
        for z in (y, x):
            if z[0] == 'fork':
                r = self.choose(F, x, y, sa, sb, [z[1]])
                if r:
                    return r
        if y[0] == 'fork':
            return ('sb', self.way(S.assume(y[1], True, F), x, y[2], sa, sb),
                    self.way(S.assume(y[1], False, F), x, y[3], sa, sb))
        n, F, x = self.settle2(F, x, 'a')
        if n:
            return ('a', n, self.explore(F, x, y, sa, sb))
        if x[0] == 'fork':
            return ('sa', self.way(S.assume(x[1], True, F), x[2], y, sa, sb),
                    self.way(S.assume(x[1], False, F), x[3], y, sa, sb))
        f = X.callee(x[1]) if x[0] == 'next' and not X.at_loop(x[1]) else None
        g = X.callee(y[1]) if y[0] == 'next' and not X.at_loop(y[1]) else None
        if f is not None and g is not None and not self.panics(self.B, y):
            if self.new:
                raise Relayout('slot')
            e = self.settled(F, x, y)
            if e:
                return ('tv', e[0], self.explore(F, X.substitute(x, e, {}), X.substitute(y, e, {}), sa, sb))
            r = self.meet(F, x[1], y[1], f, g, sa, sb)
            if r is not None:
                return r
        for z, h, M, k in ((x, f, self.A, 'a'), (y, g, self.B, 'b')):
            if h is not None and not self.panics(M, z):
                if self.active(M, z[1], h) > 4:
                    raise Fail('recursive call without a partner')
                G, u = self.one(F, z[1], int(k == 'b'))
                return (k, 1, self.explore(G, *((u, y) if k == 'a' else (x, u)), sa, sb))
        if self.panics(self.B, y) and x[0] == 'next' and sa[1] < 4:
            return ('a', 1, self.explore(F, self.step_a(F, x[1]), y, (sa[0], sa[1] + 1), sb))
        if x[0] == 'next' and sa[0] and X.pos(x[1]) == self.home.key[0]:
            return ('a', 1, self.explore(F, self.step_a(F, x[1]), y, (sa[0] - 1, 0), sb))
        if y[0] == 'next' and sb[0] and X.pos(y[1]) == self.home.key[1]:
            F, y = self.step_b(F, y[1])
            return ('b', 1, self.explore(F, x, y, sa, (sb[0] - 1, 0)))
        if self.panics(self.B, y):
            raise Fail('only the second build panics')
        if self.new:
            raise Relayout('slot')
        if x[0] == 'next' or y[0] != 'next':
            e = self.settled(F, x, y)
            if e:
                return ('tv', e[0], self.explore(F, X.substitute(x, e, {}), X.substitute(y, e, {}), sa, sb))
        if x[0] == 'next' and y[0] == 'next':
            dead = X.dead_slots(x[1]) + X.dead_slots(y[1])
            r = self.choose(F, x, y, sa, sb, [v for v, d in zip(X.slots(x[1]) + X.slots(y[1]), dead) if not d and v.h[0] not in t.MEMS])
            if r:
                return r
            return self.wide and self.use(F, x, y, sa, sb) or self.arrive(F, x[1], y[1])
        if x[0] == 'next' or y[0] == 'next':
            if S.absurd(F):
                return ('abs',)
            if (sa if x[0] == 'next' else sb)[1] > 40:
                raise Fail('one side loops alone')
            if x[0] == 'next':
                return ('a', 1, self.explore(F, self.step_a(F, x[1]), y, (sa[0], sa[1] + 1), sb))
            F, y = self.step_b(F, y[1])
            return ('b', 1, self.explore(F, x, y, sa, (sb[0], sb[1] + 1)))
        if x[0] != y[0]:
            return self.stuck(F, 'one side traps')
        k = 1 if x[0] == 'trap' else 2
        if x[0] == 'ok' and any(p is not q for p, q in zip(x[1], y[1])):
            r = self.choose(F, x, y, sa, sb, [v for p, q in zip(x[1], y[1]) if p is not q for v in (p, q)])
            if r:
                return r
            return self.use(F, x, y, sa, sb) or self.stuck(F, 'result')
        if x[k].h != ('os',) or y[k].h != ('os',) or x[k].kids[0] is not y[k].kids[0]:
            raise Fail('memory')
        if x[k + 2] is not y[k + 2]:
            raise Fail('world')
        z = t.cst(W, 0)
        if not self.same_globals(put(x[k + 1], 0, z), put(y[k + 1], self.spj, z)) or x[0] == 'ok' and (
                x[k + 1][0] is not x[k].kids[2] or self.spj < len(y[k + 1]) and y[k + 1][self.spj] is not y[k].kids[2]):
            raise Fail('globals')
        return ('fin',)


def one_mode(A, B, f, g, mode, seconds, wide, dbg):
    lay, K = [[], []], 0
    for _ in range(24):
        X.restart()
        P = StackProver(A, B, mode, seconds, lay, K, dbg)
        P.priv, P.wide = X.reaches_indirect(A, f) or X.reaches_indirect(B, g), wide
        new = None
        try:
            pairs, cuts = P.prove(f, g)
            if P.new:
                raise Relayout('slot')
            return P, pairs, cuts
        except Relayout as e:
            if e.args[0] == 'depth':
                K = max(K, (e.args[1] + 15) & ~15)
                new = lay
            wider = [widen(lay[k], [(op, d) for s, op, d in P.new if s == k]) for k in (0, 1)]
            if new is None and wider == lay:
                raise Fail('no layout')
            lay = wider
    raise Fail('no layout')


def prove_stack(A, B, f, g, seconds=4, wide=(0, 2, 1), dbg=False):
    why = {}
    for z in wide:
        for mode in ('any', 'init'):
            k = mode + ('', ' wide', ' laps')[z]
            try:
                return (*one_mode(A, B, f, g, mode, seconds, z, dbg), why)
            except Fail as e:
                why[k] = str(e)
            except RecursionError:
                why[k] = 'recursion limit'
    return None, None, None, why
