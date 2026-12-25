"""Look for a certificate that two functions agree. Untrusted: Lean replays the result.

Both functions run symbolically until each stands at a loop header, at a call, or at its end.
When both stand at loop headers the pair of positions becomes a cut point. Its relation starts
as everything the two states have in common on the first visit and is weakened, by an affine
join, until every later visit fits it. Facts on the path are kept while every visit has them.
"""
import itertools
import time
from . import terms as t
from . import step as S


class Fail(Exception):
    pass


class Budget(Fail):
    pass


_fresh = itertools.count(2000)
VS = {'mem': 'vmem', 'world': 'vworld'}


def sort(x):
    k = x.h[0]
    if k in t.MEMS:
        return 'mem'
    if k in ('vworld', 'rworld'):
        return 'world'
    return t.ty(x)


def fresh(s):
    h = (VS[s],) if s in VS else ('var', s)
    return t.leaf(h, next(_fresh))


# ---- sums as dictionaries

def tolin(w, x):
    d, x = {}, t.to_sum(w, x)
    while t.is_sum(w, x):
        d[x.kids[0]] = x.n
        x = x.kids[1]
    return x.n, d


def fromlin(w, c, d):
    r = t.cst(w, c)
    for a, k in d.items():
        r = t.add(w, r, t.scale(w, k, a))
    return r


class Basis:
    """rows of the joint coefficient matrix, reduced over the integers modulo 2^w"""

    def __init__(self, w):
        self.m = (1 << t.BITS[w]) - 1
        self.rows = []

    def reduce(self, r, c):
        m, r, comb = self.m, dict(r), {}
        for p, inv, row, cb, c0 in self.rows:
            k = r.get(p, 0)
            z = row[p] & -row[p]
            if not k or k % z:
                continue
            zz = (m + 1) // z
            q = (k // z) * inv % zz
            if q > zz // 2:
                q = (q - zz) & m
            for a, x in row.items():
                y = (r.get(a, 0) - q * x) & m
                if y:
                    r[a] = y
                else:
                    r.pop(a, None)
            for v, x in cb.items():
                comb[v] = (comb.get(v, 0) + q * x) & m
            c = (c - q * c0) & m
        return r, comb, c

    def insert(self, r, comb, c, var):
        m = self.m
        p = min(r, key=lambda a: (r[a] & -r[a], min(r[a], m + 1 - r[a]), a == 'k'))
        cb = {v: -x & m for v, x in comb.items()}
        cb[var] = 1
        self.rows.append((p, pow(r[p] // (r[p] & -r[p]), -1, m + 1), r, cb, c))


INT = {'i32': 'w32', 'i64': 'w64'}


def join(V1, V2):
    """the strongest pattern we can write that has both vectors as instances"""
    n = len(V1)
    out, th1, th2, same = [None] * n, {}, {}, {}
    bases = {'w32': Basis('w32'), 'w64': Basis('w64')}

    def row(a, b, w):
        c1, d1 = tolin(w, a)
        c2, d2 = tolin(w, b)
        r = {(1, x): k for x, k in d1.items()}
        r.update({(2, x): k for x, k in d2.items()})
        if c1 != c2:
            r['k'] = (c1 - c2) & bases[w].m
        return r, c1

    def new(a, b):
        v = fresh(sort(a))
        th1[v.n], th2[v.n] = a, b
        return v

    def lin(a, b, w):
        r, c = row(a, b, w)
        r, comb, c = bases[w].reduce(r, c)
        return (None, (r, comb, c)) if r else (fromlin(w, c, comb), None)

    def au(a, b, d=0):
        if d > 6 or sort(a) != sort(b):
            return None
        s = sort(a)
        if s in INT:
            x, _ = lin(a, b, INT[s])
            if x is not None:
                return x
        elif (a, b) in same:
            return same[a, b]
        elif a is b and not a.kids and a.h[0] not in t.VARS:
            return a
        if a.h != b.h or a.n != b.n or not a.kids or a.h[0] in ('sum', 'call', 'rval', 'rmem', 'rglob', 'rworld'):
            return a if a is b and a.h == ('nil',) else None
        ch = [x if x.h == ('nil',) else au(x, y, d + 1) for x, y in zip(a.kids, b.kids)]
        return None if None in ch else t.mk(a.h, a.n, *ch)
    ints = []
    for i, (a, b) in enumerate(zip(V1, V2)):
        if sort(a) in INT:
            ints.append(i)
        elif a is b and a.h[0] in ('cf32', 'cf64'):
            out[i] = a
        else:
            if (a, b) not in same:
                same[a, b] = new(a, b)
            out[i] = same[a, b]

    def cost(i):
        w = INT[sort(V1[i])]
        r, _ = row(V1[i], V2[i], w)
        M = bases[w].m + 1
        return w, len(r) > 0, max([min(x, M - x) for a, x in r.items() if a != 'k'], default=0), len(r), i
    for i in sorted(ints, key=cost):
        w = INT[sort(V1[i])]
        x, rest = lin(V1[i], V2[i], w)
        if x is None:
            x = au(V1[i], V2[i])
            if x is None:
                x = new(V1[i], V2[i])
            elif x.h[0] in ('con', 'sum'):
                out[i] = x
                continue
            bases[w].insert(*rest, x)
        out[i] = x
    return out, th1, th2


def inverse(th, var):
    inv = {}
    for v, x in th.items():
        if x.h[0] in ('con', 'cf32', 'cf64'):
            continue
        e = var[v]
        if x.h[0] == 'sum':
            w = x.h[1]
            c, d = tolin(w, x)
            if len(d) == 1:
                (a, k), = d.items()
                if k in (1, (1 << t.BITS[w]) - 1):
                    y = t.sub(w, e, t.cst(w, c))
                    inv.setdefault(a, y if k == 1 else t.scale(w, k, y))
        inv[x] = e
    return inv


def mapback(x, inv, memo):
    if x in memo:
        return memo[x]
    r = inv.get(x)
    if r is None:
        if not x.kids:
            r = None if x.h[0] in t.VARS else x
        elif x.h[0] not in ('call', 'rval', 'rmem', 'rglob', 'rworld'):
            ch = [mapback(k, inv, memo) for k in x.kids]
            r = None if None in ch else t.mk(x.h, x.n, *ch)
    memo[x] = r
    return r


# ---- states as vectors

def fr_slots(f):
    v = list(f.stack)
    for c in f.ctls:
        v += c[2] if c[0] == 'blk' else c[3]
    return v + list(f.locals)


def slots(s):
    v = fr_slots(s.fr)
    for f in s.up:
        v += fr_slots(f)
    return v + [s.mem, *s.gs, s.w]


def rebuild(s, it):
    def tk(n):
        return tuple(next(it) for _ in range(n))

    def fr(f):
        st = tk(len(f.stack))
        cs = tuple(('blk', c[1], tk(len(c[2])), c[3]) if c[0] == 'blk' else ('lp', c[1], c[2], tk(len(c[3])), c[4], c[5])
                   for c in f.ctls)
        return S.Fr(f.code, st, cs, tk(len(f.locals)), f.rts)
    f = fr(s.fr)
    up = tuple(fr(u) for u in s.up)
    return S.St(f, up, next(it), tk(len(s.gs)), next(it))


def fr_pos(f):
    return (id(f.code[0]), f.code[1], len(f.stack), tuple((c[0], id(c[-1][0]), c[-1][1]) for c in f.ctls))


def pos(s):
    return tuple(fr_pos(f) for f in (s.fr,) + s.up)


def at_loop(s):
    f = s.fr
    return f.code[1] == 0 and f.ctls and f.ctls[0][0] == 'lp' and f.ctls[0][4][0] is f.code[0]


def callee(s):
    code, pc = s.fr.code
    return code[pc][1] if pc < len(code) and code[pc][0] == 'call' else None


class Cut:
    __slots__ = ('key', 'a', 'b', 'vec', 'facts', 'visits', 'script', 'index')


MODES = ('any', 'mixed', 'init')


class Prover:
    """one pair of modules under one description of the globals at entry"""

    def __init__(self, A, B, mode='any', seconds=4, steps=60000):
        self.A, self.B, self.mode, self.priv = A, B, mode, False
        self.deadline, self.left = time.time() + seconds, steps
        self.recA, self.recB = recursive(A), recursive(B)
        self.weak, self.deadA, self.deadB = False, noreturn(A), noreturn(B)
        self.min = 0
        if mode != 'any' and A.m.mems and B.m.mems:
            self.min = min(A.m.mems[0][0], B.m.mems[0][0]) * 65536
        self.ga, self.gb = self._globals()
        self.ea, self.eb = self._entry()
        self.nomatch = set()

    def _globals(self):
        A, B = self.A, self.B
        if self.mode == 'any':
            if A.gts != B.gts:
                raise Fail('different globals')
            g = tuple(t.leaf(('var', T), 1100 + i) for i, T in enumerate(A.gts))
            return g, g
        out = []
        for M, N in ((A, B), (B, A)):
            g = []
            if len(M.gts) != len(M.m.globals):
                raise Fail('imported globals')
            for i, (T, mut, init) in enumerate(M.m.globals):
                other = N.m.globals[i] if i < len(N.m.globals) else (None, False)
                c = constant(T, init)
                if (mut and other[1] and other[0] == T) or c is None:
                    g.append(t.leaf(('var', T), 1100 + i))
                else:
                    g.append(c)
            out.append(tuple(g))
        va = {g.n: g for g in out[0] if g.h[0] == 'var'}
        if any(g.h[0] == 'var' and va.get(g.n) is not g for g in out[1]):
            raise Fail('different globals')
        return out

    def _entry(self):
        """the globals of the first pair at entry: the template, or the initial values"""
        if self.mode != 'init':
            return self.ga, self.gb
        ea, eb = (tuple(constant(T, init) for T, _, init in M.m.globals) for M in (self.A, self.B))
        if None in ea + eb or any(v.h[0] == 'var' and ea[i] is not eb[i] for i, v in enumerate(self.ga)):
            raise Fail('different initial globals')
        return ea, eb

    def start(self, M, f, gs):
        p, r = M.ftype(f)
        fn = M.m.funcs[f - M.nimp]
        if f < M.nimp or any(x not in S.ZERO for x in fn[1]):
            raise Fail('entry')
        ls = tuple(t.leaf(('var', T), i) for i, T in enumerate(p)) + tuple(S.ZERO[x]() for x in fn[1])
        return S.St(S.Fr((fn[2], 0), (), (), ls, tuple(r)), (), t.leaf(('vmem',), 1000), gs, t.leaf(('vworld',), 1001))

    def prove(self, f, g):
        """pairs and cut points, each with a script"""
        self.root = f, g
        self.cuts, self.todo, self.pairs, self.need = {}, [], {}, [(f, g)]
        for _ in range(6):
            self.settle_all()
            r = self.record(f, g)
            if r:
                return r
        raise Fail('unstable')

    def settle_all(self):
        while self.need or self.todo:
            if self.need:
                p = self.need.pop()
                if p not in self.pairs:
                    self.pairs[p] = None
                    self.run_pair(p)
            else:
                c = self.cuts[self.todo.pop(0)]
                c.visits += 1
                if c.visits > 24:
                    raise Fail('no convergence')
                self.run_cut(c)

    def record(self, f, g):
        """the scripts, once every visit fits its cut point"""
        order = [(f, g)] + [p for p in self.pairs if p != (f, g)]
        self.pair_index = {p: i for i, p in enumerate(order)}
        live = [c for c in self.cuts.values()]
        for i, c in enumerate(live):
            c.index = i
        for p in order:
            self.pairs[p] = self.run_pair(p)
        for c in live:
            c.script = self.run_cut(c)
        self.need = [p for p in self.need if p not in self.pairs]
        return None if self.need or self.todo else (order, live)

    def entry_facts(self):
        return ((t.inb(t.leaf(('vmem',), 1000), t.cst('w32', 0), self.min), True),) if self.min else ()

    def run_pair(self, p):
        f, g = p
        if self.A.ftype(f) != self.B.ftype(g):
            raise Fail('types')
        ea, eb = (self.ea, self.eb) if p == self.root else (self.ga, self.gb)
        a, b = self.start(self.A, f, ea), self.start(self.B, g, eb)
        return self.explore(self.entry_facts(), ('next', a), ('next', b), 0, 0)

    def run_cut(self, c):
        x, y = S.step(self.A, self.priv, c.a), S.step(self.B, self.priv, c.b)
        return ('a', 1, ('b', 1, self.explore(c.facts, x, y, 0, 0)))

    def settle(self, M, F, x):
        """run one side to its next event: number of steps, and the outcome there"""
        n = 0
        while True:
            x = S.reduce(F, x)
            if x[0] == 'bad':
                raise Fail(x[1])
            if x[0] != 'next' or at_loop(x[1]):
                return n, x
            f = callee(x[1])
            if f is not None:
                return n, x
            x = S.step(M, self.priv, x[1])
            n += 1
            self.left -= 1
            if self.left < 0 or (n % 64 == 0 and time.time() > self.deadline):
                raise Budget('budget')

    def explore(self, F, x, y, sa, sb):
        if time.time() > self.deadline:
            raise Budget('budget')
        n, x = self.settle(self.A, F, x)
        if n:
            return ('a', n, self.explore(F, x, y, sa, sb))
        if x[0] == 'fork':
            return ('sa', self.explore(S.assume(x[1], True, F), x[2], y, sa, sb),
                    self.explore(S.assume(x[1], False, F), x[3], y, sa, sb))
        n, y = self.settle(self.B, F, y)
        if n:
            return ('b', n, self.explore(F, x, y, sa, sb))
        if y[0] == 'fork':
            return ('sb', self.explore(S.assume(y[1], True, F), x, y[2], sa, sb),
                    self.explore(S.assume(y[1], False, F), x, y[3], sa, sb))
        f = callee(x[1]) if x[0] == 'next' else None
        g = callee(y[1]) if y[0] == 'next' else None
        if self.weak and (f in self.deadA or x[0] == 'trap') and (g in self.deadB or y[0] == 'trap'):
            return ('dead',)
        if f is not None and g is not None:
            r = self.match(F, x[1], y[1], f, g, sa, sb)
            if r is not None:
                return r
        if f is not None:
            if f < self.A.nimp or len(x[1].up) > 12 or (f in self.recA and active(self.A, x[1], f)):
                raise Fail('recursive call without a partner')
            return ('a', 1, self.explore(F, S.step(self.A, self.priv, x[1]), y, sa, sb))
        if g is not None:
            if g < self.B.nimp or len(y[1].up) > 12 or (g in self.recB and active(self.B, y[1], g)):
                raise Fail('recursive call without a partner')
            return ('b', 1, self.explore(F, x, S.step(self.B, self.priv, y[1]), sa, sb))
        if x[0] == 'next' and y[0] == 'next':
            return self.arrive(F, x[1], y[1])
        if x[0] == 'next' or y[0] == 'next':
            if (sa if x[0] == 'next' else sb) > 8:
                raise Fail('one side loops alone')
            if x[0] == 'next':
                return ('a', 1, self.explore(F, S.step(self.A, self.priv, x[1]), y, sa + 1, sb))
            return ('b', 1, self.explore(F, x, S.step(self.B, self.priv, y[1]), sa, sb + 1))
        if x[0] != y[0]:
            raise Fail('one side traps')
        k = 1 if x[0] == 'trap' else 2
        if x[0] == 'ok' and any(p is not q for p, q in zip(x[1], y[1])):
            raise Fail('result')
        if x[k] is not y[k]:
            raise Fail('memory')
        if x[k + 2] is not y[k + 2]:
            raise Fail('world')
        if not self.same_globals(x[k + 1], y[k + 1]):
            raise Fail('globals')
        return ('fin',)

    def same_globals(self, ga, gb):
        th = {}
        for v, g in zip(self.ga + self.gb, ga + gb):
            if v.h[0] == 'var':
                if th.setdefault(v.n, g) is not g:
                    return False
            elif v is not g:
                return False
        return True

    def match(self, F, a, b, f, g, sa, sb):
        A, B = self.A, self.B
        if f < A.nimp or g < B.nimp or A.ftype(f) != B.ftype(g) or (f, g) in self.nomatch or \
                (self.mode == 'init' and (f, g) == self.root):
            return None
        p, r = A.ftype(f)
        n = len(p)
        as_, bs = a.fr.stack[:n][::-1], b.fr.stack[:n][::-1]
        if as_ != bs or a.mem is not b.mem or a.w is not b.w or not self.same_globals(a.gs, b.gs):
            return None
        if self.min and not S.known(F, t.inb(a.mem, t.cst('w32', 0), self.min)):
            return None

        def lst(l):
            z = t.nil()
            for x in reversed(l):
                z = t.node(('cons',), 0, x, z)
            return z
        c = t.node(('call',), f, lst(as_), t.node(('pair',), 0, a.mem, lst(a.gs)), a.w)
        vs = tuple(t.node(('rval', T), i, c) for i, T in enumerate(r))
        th = {}
        for i, v in enumerate(self.ga):
            if v.h[0] == 'var':
                th.setdefault(v.n, t.node(('rglob', v.h[1]), i, c))
        mem, w = t.node(('rmem',), 0, c), t.node(('rworld',), 0, c)

        def after(s, tmpl):
            code, pc = s.fr.code
            fr = s.fr._replace(code=(code, pc + 1), stack=vs[::-1] + s.fr.stack[n:])
            return ('next', S.St(fr, s.up, mem, tuple(t.inst(th, v, {}) for v in tmpl), w))
        self.need.append((f, g)) if self.pairs.get((f, g), 0) == 0 else None
        q = self.explore(F, after(a, self.ga), after(b, self.gb), sa, sb)
        return ('call', (f, g), q)

    def arrive(self, F, a, b):
        key = (pos(a), pos(b))
        vec = slots(a) + slots(b)
        c = self.cuts.get(key)
        stable = c is not None
        if c is None:
            c = self.cuts[key] = Cut()
            c.visits, c.key = 0, key
            c.vec, t1, _ = join(vec, vec)
            var = {v.n: v for v in c.vec if v.h[0] in t.VARS}
            inv, memo = inverse(t1, var), {}
            facts = []
            for x, v in F:
                r = mapback(x, inv, memo)
                if r is not None and r.h[0] != 'con':
                    facts += S.assume(r, v, ())
            c.facts = tuple(dict.fromkeys(facts))
        th = {p.n: x for p, x in zip(c.vec, vec) if p.h[0] in t.VARS}
        memo = {}
        if all(t.inst(th, p, memo) is x for p, x in zip(c.vec, vec)):
            keep = tuple((f, v) for f, v in c.facts if S.known(F, t.inst(th, f, memo)) == v)
            if len(keep) != len(c.facts):
                c.facts, stable = keep, False
        else:
            stable = False
            old, oldf = c.vec, c.facts
            c.vec, t1, t2 = join(old, vec)
            var = {v.n: v for v in c.vec if v.h[0] in t.VARS}
            nf = []
            for ths, fs, oth, ofs in ((t1, oldf, t2, F), (t2, F, t1, oldf)):
                inv, m1, m2 = inverse(ths, var), {}, {}
                for x, v in fs:
                    r = mapback(x, inv, m1)
                    if r is not None and r.h[0] != 'con' and S.known(ofs, t.inst(oth, r, m2)) == v:
                        nf += S.assume(r, v, ())
            c.facts = tuple(dict.fromkeys(nf))
            th = t2
        if not stable:
            it = iter(c.vec)
            c.a = rebuild(a, it)
            c.b = rebuild(b, it)
            if key not in self.todo:
                self.todo.append(key)
        return ('cut', key, dict(th))


def active(M, s, f):
    """is a call of function `f` already open in state `s`?"""
    return any(M.path[id(x.code[0])][0] == f - M.nimp for x in (s.fr,) + s.up)


def constant(T, init):
    if len(init) == 1 and init[0][0] in ('i32.const', 'i64.const'):
        return t.cst('w32' if T == 'i32' else 'w64', init[0][1])
    return None


def noreturn(M):
    """functions that never return: every way through their body ends in a trap, in a loop, or in
    a call of another such function"""
    N = set(range(M.nimp, M.nimp + len(M.m.funcs)))

    def seq(code, out):
        """may the end be reached? `out` collects the labels that may be reached, seen from here"""
        for i in code:
            o = i[0]
            if o in ('unreachable',):
                return False
            if o == 'return':
                out.add(None)
                return False
            if o == 'br':
                out.add(i[1])
                return False
            if o == 'br_if':
                out.add(i[1])
            elif o == 'br_table':
                out.update(i[1])
                out.add(i[2])
                return False
            elif o == 'call':
                if i[1] in N:
                    return False
            elif o in ('block', 'loop', 'if'):
                sub, fall = set(), False
                for c in i[2:]:
                    fall = seq(c, sub) or fall
                out.update(None if x is None else x - 1 for x in sub if x is None or x > 0)
                if not fall and not (o != 'loop' and 0 in sub):
                    return False
        return True
    while True:
        bad = set()
        for f in N:
            out = set()
            if seq(M.m.funcs[f - M.nimp][2], out) or out:
                bad.add(f)
        if not bad:
            return N
        N -= bad


def recursive(M):
    """functions on a cycle of the call graph; an indirect call may reach every table entry"""
    n, g = M.nimp, {}
    tab = {f for f in (M.table or {}).values() if f is not None}

    def walk(code, out):
        for i in code:
            if i[0] in ('block', 'loop', 'if'):
                for c in i[2:]:
                    walk(c, out)
            elif i[0] == 'call':
                out.add(i[1])
            elif i[0] == 'call_indirect':
                out |= tab
        return out
    for k, f in enumerate(M.m.funcs):
        g[k + n] = walk(f[2], set())
    rec = set()
    for k in g:
        seen, todo = set(), list(g[k])
        while todo:
            x = todo.pop()
            if x == k:
                rec.add(k)
                break
            if x not in seen:
                seen.add(x)
                todo += g.get(x, ())
    return rec


def reaches_indirect(M, f):
    seen, todo = set(), [f]
    tab = [x for x in (M.table or {}).values() if x is not None]

    def walk(code):
        r = False
        for i in code:
            if i[0] in ('block', 'loop', 'if'):
                r = any([walk(c) for c in i[2:]]) or r
            elif i[0] == 'call':
                todo.append(i[1])
            elif i[0] == 'call_indirect':
                r = True
        return r
    while todo:
        x = todo.pop()
        if x in seen or x < M.nimp:
            continue
        seen.add(x)
        if walk(M.m.funcs[x - M.nimp][2]):
            return True
    return False


def prove_pair(A, B, f, g, seconds=4, weak=(False, True)):
    """a certificate, or the reason why there is none, over the three descriptions of the globals"""
    why = {}
    priv = reaches_indirect(A, f) or reaches_indirect(B, g)
    for w, mode in itertools.product(weak, MODES):
        t.reset()
        try:
            P = Prover(A, B, mode, seconds)
            P.priv, P.weak = priv, w
            pairs, cuts = P.prove(f, g)
            return P, pairs, cuts, why
        except Fail as e:
            why[mode + ' weak' * w] = str(e)
        except RecursionError:
            why[mode + ' weak' * w] = 'recursion limit'
    return None, None, None, why
