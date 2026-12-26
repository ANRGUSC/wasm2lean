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


class Stop(Exception):
    """the time of the whole row is over; not a `Fail`, so that no class or mode goes on after it"""


class Clock:
    """two limits by the wall clock, looked at by a repeating timer: a mode ends soon after its own deadline
    even inside one long step, and nothing goes on after the end of the row"""
    row = mode = float('inf')

    @classmethod
    def ring(cls, *_):
        now = time.time()
        if now > cls.row:
            raise Stop('time')
        if now > cls.mode:
            cls.mode = float('inf')
            raise Budget('time')


_fresh = itertools.count(2000)
VS = {'mem': 'vmem', 'world': 'vworld'}


def sort(x):
    k = x.h[0]
    if k in t.MEMS:
        return 'mem'
    if k in ('vworld', 'rworld'):
        return 'world'
    return t.ty(x)


def restart():
    """start the terms and the names over, so that a certificate does not depend on the ones before"""
    global _fresh
    _fresh = itertools.count(2000)
    t.reset()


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


def live_in(code, pc, labels, after):
    """the locals that the code from a position on reads before it writes them"""
    live = after
    for i in reversed(code[pc:]):
        o = i[0]
        if o == 'local.get':
            live = live | {i[1]}
        elif o in ('local.set', 'local.tee'):
            live = live - {i[1]}
        elif o == 'block':
            live = live_in(i[2], 0, [live] + labels, live)
        elif o == 'if':
            live = live_in(i[2], 0, [live] + labels, live) | live_in(i[3], 0, [live] + labels, live)
        elif o == 'loop':
            live = live_loop(i[2], labels, live)
        elif o == 'br':
            live = target(labels, i[1])
        elif o == 'br_if':
            live = live | target(labels, i[1])
        elif o == 'br_table':
            live = target(labels, i[2]).union(*(target(labels, l) for l in i[1]))
        elif o in ('return', 'unreachable'):
            live = frozenset()
    return live


def target(labels, l):
    return labels[l] if l < len(labels) else frozenset()


def live_loop(body, labels, after):
    head = frozenset()
    while True:
        new = live_in(body, 0, [head] + labels, after)
        if new <= head:
            return head
        head = head | new


def live_frame(f):
    """the locals of a frame that matter from its position on"""
    labels, after = [], frozenset()
    for c in reversed(f.ctls):
        rest = c[3] if c[0] == 'blk' else c[5]
        after = live_in(*rest, labels, after)
        labels = [after if c[0] == 'blk' else live_loop(c[4][0], labels, after)] + labels
    return live_in(*f.code, labels, after)


def dead_slots(s):
    """for each slot of a state: is it a local that nobody reads again?"""
    out = []
    for f in (s.fr,) + s.up:
        n, live = len(fr_slots(f)) - len(f.locals), live_frame(f)
        out += [False] * n + [i not in live for i in range(len(f.locals))]
    return out + [False] * (len(slots(s)) - len(out))


PAIRED = ('inb', 'sep', 'rel')


def join(V1, V2, scaled=False, dead=(), F1=(), F2=()):
    """the strongest pattern we can write that has both vectors as instances, and facts that may hold in both"""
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
            w = INT[s]
            x, _ = lin(a, b, w)
            if x is not None:
                return x
            if a.h == b.h == ('bin', w, 'and') and a.kids[1] is b.kids[1] and t.num(w, a.kids[1]):
                # x & (2^k - 1) does not see multiples of 2^k in x
                m = t.num(w, a.kids[1])
                r, c = row(a.kids[0], b.kids[0], w)
                r, comb, c = bases[w].reduce(r, c)
                if m & (m + 1) == 0 and all(k % (m + 1) == 0 for k in r.values()):
                    return t.binop(w, 'and', fromlin(w, c, comb), a.kids[1])
        elif (a, b) in same:
            return same[a, b]
        elif a is b and not a.kids and a.h[0] not in t.VARS:
            return a
        if a.h != b.h or a.n != b.n or not a.kids or a.h[0] in ('sum', 'call', 'rval', 'rmem', 'rglob', 'rworld'):
            return a if a is b and a.h == ('nil',) else None
        ch = [x if x.h == ('nil',) else au(x, y, d + 1) for x, y in zip(a.kids, b.kids)]
        return None if None in ch else t.mk(a.h, a.n, *ch)

    def left(rest, w):
        """what is left of a slot after the relations so far, when both sides have the same shape there"""
        r, comb, c = rest
        if 'k' in r or len(r) > 8:
            return None
        p, q = ([(a[1], k if a[0] == i else 0) for a, k in r.items() if a[0] == i] for i in (1, 2))
        if len(p) != len(q) or not p:
            return None
        x = fromlin(w, c, comb)
        for a, k in p:
            for b, l in q:
                if k == l and a.h == b.h and a.kids:
                    z = au(a, b)
                    if z is not None:
                        x = t.add(w, x, t.scale(w, k, z))
                        q.remove((b, l))
                        break
            else:
                return None
        return x
    ints = []
    for i, (a, b) in enumerate(zip(V1, V2)):
        if dead and dead[i] and sort(a) not in VS:
            out[i] = new(a, b)
        elif sort(a) in INT:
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
    late = []
    if scaled:
        # only slots that move by a constant take part in linear relations
        late = [i for i in ints if t.num(INT[sort(V1[i])], t.sub(INT[sort(V1[i])], V2[i], V1[i])) is None]
        ints = [i for i in ints if i not in late]
    for i in sorted(ints, key=lambda i: cost(i)[:2] + (V1[i].size, *cost(i)[2:4], i) if scaled else cost(i)):
        w = INT[sort(V1[i])]
        x, rest = lin(V1[i], V2[i], w)
        if x is None and rest[0] and scaled:
            r, comb, c = rest
            z = min(k & -k for k in r.values())
            if z > 1:
                v = fresh(sort(V1[i]))
                M = bases[w].m

                def part(k):
                    k &= M
                    return (k if k <= M // 2 else k - M - 1) // z
                th1[v.n] = fromlin(w, 0, {a[1]: part(k) for a, k in r.items() if a != 'k' and a[0] == 1})
                th2[v.n] = fromlin(w, part(-r.get('k', 0)), {a[1]: part(-k) for a, k in r.items() if a != 'k' and a[0] == 2})
                bases[w].insert({a: part(k) & M for a, k in r.items()}, {}, 0, v)
                out[i] = t.add(w, fromlin(w, c, comb), t.scale(w, z, v))
                continue
        if x is None:
            x = au(V1[i], V2[i])
            x = left(rest, w) if x is None and scaled else x
            if x is None:
                x = new(V1[i], V2[i])
            elif x.h[0] in ('con', 'sum'):
                out[i] = x
                continue
            bases[w].insert(*rest, x)
        out[i] = x
    def climb(i, w):
        """a slot that moves by the same term D in every lap: start + laps * D"""
        one, m = t.cst(w, 1), bases[w].m
        laps = next(((v, th1[v]) for v in list(th1) if t.num(w, th1[v]) is not None and sort(th1[v]) == sort(V1[i]) and
                     t.sub(w, th2[v], th1[v]) is one), None)
        if laps is None:
            return None

        def still(x):
            c, d = tolin(w, x)
            r = t.cst(w, c)
            for a, k in d.items():
                y = lin(a, a, w)[0] or au(a, a)
                if y is None or t.is_sum(w, y) and y.n != 1 and y.kids[0].h[0] not in t.VARS:
                    return None
                r = t.add(w, r, t.scale(w, k, y))
            return r
        d = t.sub(w, V2[i], V1[i])
        if holds(d, 'ld'):          # a sum of what the laps read
            return None
        a, d = still(V1[i]), still(d)
        v = t.leaf(('var', sort(V1[i])), laps[0])
        return None if a is None or d is None else t.add(w, a, t.mul(w, t.sub(w, v, laps[1]), d))

    for i in late:
        w = INT[sort(V1[i])]
        x = climb(i, w)
        if x is not None:
            out[i] = x
            continue
        if scaled == 2:         # a relation with the slots before, such as `count = n - i`
            x, rest = lin(V1[i], V2[i], w)
            if x is None:
                x = au(V1[i], V2[i])
                x = left(rest, w) if x is None and scaled else x
                if x is None or x.h[0] not in ('con', 'sum'):
                    x = x or new(V1[i], V2[i])
                    bases[w].insert(*rest, x)
            out[i] = x
            continue
        (c1, _), (c2, _) = tolin(w, V1[i]), tolin(w, V2[i])
        a, b = (t.sub(w, x, t.cst(w, c1)) for x in (V1[i], V2[i]))
        if (a, b) not in same:
            x = au(a, b)
            same[a, b] = new(a, b) if x is None else x
        out[i] = t.add(w, same[a, b], t.cst(w, c1))
    sizes, more = {}, []
    for (a, b), x in same.items():
        if a.h[0] in t.MEMS:
            sizes.setdefault((t.base(a), t.base(b)), x)

    def pair(a, b):
        if a.h == ('nil',) or b.h == ('nil',):
            return a if a is b else None
        if a.h[0] in t.MEMS:
            return sizes.get((a, b))
        return lin(a, b, INT[sort(a)])[0] if sort(a) == sort(b) and sort(a) in INT else None
    if len(F1) * len(F2) <= 2500:
        for x, v in F1:
            for y, u in F2:
                if u == v and x.h == y.h and x.n == y.n and x.h[0] in PAIRED:
                    ch = [pair(a, b) for a, b in zip(x.kids, y.kids)]
                    if None not in ch:
                        more.append(t.mk(x.h, x.n, *ch))
    return out, th1, th2, more


def inverse(th, var, skip=()):
    inv = {}
    for v, x in th.items():
        if v in skip:
            continue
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
                    y = y if k == 1 else t.scale(w, k, y)
                    if a is e:
                        inv[a] = y
                    else:
                        inv.setdefault(a, y)
                    continue
        inv[x] = e
        if x.h[0] in t.MEMS:
            inv.setdefault(('size', t.base(x)), e)
    return inv


SIZED = ('inb', 'inbn', 'msz', 'grok', 'sep')


def mapback(x, inv, memo):
    if x in memo:
        return memo[x]
    r = inv.get(x)
    if r is None:
        if not x.kids:
            r = None if x.h[0] in t.VARS else x
        elif x.h[0] not in ('call', 'rval', 'rmem', 'rglob', 'rworld'):
            ch = [mapback(k, inv, memo) for k in x.kids]
            if x.h[0] in SIZED:
                ch[0] = inv.get(('size', x.kids[0]))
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
    return v + [*mem_slots(s.mem), *s.gs, s.w]


SPLIT = (('ov',), ('os',))


def mem_slots(m):
    """a memory split in two is its parts: the program's memory, the frame slots, the rest, the stack pointer"""
    if m.h not in SPLIT:
        return [m]
    out, f = [m.kids[2], m.kids[0]], m.kids[1]
    while f.h[0] == 'sto':
        out.append(f.kids[2])
        f = f.kids[0]
    return out + [f]


def mem_pos(m):
    out = [m.n]
    if m.h in SPLIT:
        f = m.kids[1]
        while f.h[0] == 'sto':
            out.append((f.h[1], f.n if f.kids[1].h[0] != 'con' else f.kids[1].n))
            f = f.kids[0]
    return tuple(out)


def rebuild_mem(m, it):
    if m.h not in SPLIT:
        return next(it)
    s, p, st, f = next(it), next(it), [], m.kids[1]
    while f.h[0] == 'sto':
        st.append((f, next(it)))
        f = f.kids[0]
    f = next(it)
    a = t.sub('w32', s, t.cst('w32', m.n))
    for x, v in reversed(st):
        c = t.num('w32', x.kids[1])
        f = t.store(x.h[1], x.n if c is None else c - s.n + m.n, f, a, v)
    return t.node(m.h, m.n, p, f, s)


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
    return S.St(f, up, rebuild_mem(s.mem, it), tk(len(s.gs)), next(it))


def fr_pos(f):
    return (id(f.code[0]), f.code[1], len(f.stack), tuple((c[0], id(c[-1][0]), c[-1][1]) for c in f.ctls))


def pos(s):
    return tuple(fr_pos(f) for f in (s.fr,) + s.up) + ((mem_pos(s.mem),) if s.mem.h in SPLIT else ())


def at_loop(s):
    f = s.fr
    return f.code[1] == 0 and f.ctls and f.ctls[0][0] == 'lp' and f.ctls[0][4][0] is f.code[0]


def callee(s):
    code, pc = s.fr.code
    return code[pc][1] if pc < len(code) and code[pc][0] == 'call' else None


class Cut:
    def loose(self):
        """variables of locals that nobody reads again: no fact is stated about them"""
        return {x.n for x, d in zip(self.vec, self.dead) if d}

    __slots__ = ('key', 'a', 'b', 'vec', 'facts', 'visits', 'script', 'index', 'stride', 'entries', 'dead')


MODES = ('any', 'mixed', 'init')


class Prover:
    """one pair of modules under one description of the globals at entry"""

    def __init__(self, A, B, mode='any', seconds=4, steps=60000):
        self.A, self.B, self.mode, self.priv = A, B, mode, False
        self.deadline, self.left = time.time() + seconds, steps
        Clock.mode = self.deadline + 1
        self.recA, self.recB = recursive(A), recursive(B)
        self.wide, self.eqs, self.hits = False, False, None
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
        self.home = None
        return self.explore(self.entry_facts(), ('next', a), ('next', b), (0, 0), (0, 0))

    def run_cut(self, c):
        x, y = S.step(self.A, self.priv, c.a), S.step(self.B, self.priv, c.b)
        if self.wide:
            self.refine(c)
            x, y = S.step(self.A, self.priv, c.a), S.step(self.B, self.priv, c.b)
        self.home, p, q = c, *c.stride
        try:
            return ('a', 1, ('b', 1, self.explore(c.facts, x, y, (p - 1, 0), (q - 1, 0))))
        finally:
            self.home = None

    def begin(self, c):
        """facts and outcomes after the first step from a cut point"""
        return c.facts, S.step(self.A, self.priv, c.a), S.step(self.B, self.priv, c.b)

    def probe(self, c):
        """the visits of cut point `c` that come straight from itself; ways that fail are ignored"""
        p, q = c.stride or (1, 1)
        self.home, self.hits = c, []
        try:
            self.explore(*self.begin(c), (p - 1, 0), (q - 1, 0))
        except Budget:
            raise
        except Fail:
            pass
        finally:
            hits, self.hits, self.home = self.hits, None, None
        return hits

    def refine(self, c):
        """choose the laps, then weaken the relation and collect facts until one lap keeps both"""
        if c.stride is None:
            c.stride = (1, 1)
            for v, _ in self.probe(c):
                r = ratio(c.vec, v, len(slots(c.a)), c.dead if self.eqs or self.wide == 2 else None)
                if r != (1, 1):
                    c.stride = r
                    break
        for _ in range(40):
            hits = self.probe(c)
            change = False
            for v, F in hits:
                if fit(c.vec, v) is None:
                    self.weaken(c, v, F)
                    change = True
                    break
            if not change:
                seen, new = [(v, F, fit(c.vec, v)) for v, F in c.entries + hits], []
                var = leaves(c.vec)
                if any(th is None for *_, th in seen):
                    return
                keep = tuple(f for f in c.facts if all(S.known(F, t.inst(th, f[0], {})) == f[1] for _, F, th in seen))
                for v, F in hits:
                    inv, memo = inverse(fit(c.vec, v), var, c.loose()), {}
                    for x, b in F:
                        if (x, b) in c.facts:
                            continue
                        r = mapback(x, inv, memo)
                        if r is not None and r.h[0] != 'con':
                            for f in S.assume(r, b, ()):
                                if S.known(keep, f[0]) is None and f not in new and \
                                        all(S.known(G, t.inst(th, f[0], {})) == f[1] for _, G, th in seen):
                                    new.append(f)
                change = bool(new) or keep != c.facts
                c.facts = keep + tuple(new)
            if not change:
                return

    def weaken(self, c, vec, F):
        old, oldf = c.vec, c.facts
        c.vec, t1, t2, more = join(old, vec, self.wide, c.dead, oldf, F if self.eqs else ())
        var = leaves(c.vec)
        nf = []
        for ths, fs, oth, ofs in ((t1, oldf, t2, F), (t2, F, t1, oldf)):
            inv, m1, m2 = inverse(ths, var, c.loose()), {}, {}
            for x, v in fs:
                r = mapback(x, inv, m1)
                if r is not None and r.h[0] != 'con' and S.known(ofs, t.inst(oth, r, m2)) == v:
                    nf += S.assume(r, v, ())
        it = iter(c.vec)
        c.a, c.b = rebuild(c.a, it), rebuild(c.b, it)
        nf += self.always(c)
        for x in self.tests(c) + [x for x in more if x.h[0] != 'con']:
            m1, m2 = {}, {}
            v = S.known(oldf, t.inst(t1, x, m1))
            if v is not None and S.known(F, t.inst(t2, x, m2)) == v:
                nf += S.assume(x, v, ())
        if self.wide == 2 or (self.eqs and self.wide):
            for v in var.values():
                if v.h == ('var', 'i32') and v.n not in c.loose():
                    for n in (2, 4, 8, 16, 32):
                        x = t.rel('w32', 'ltU', v, t.cst('w32', n))
                        if S.known(oldf, t.inst(t1, x, {})) and S.known(F, t.inst(t2, x, {})):
                            nf.append((x, True))
                            break
        if self.wide:
            for i, x in enumerate(c.vec):
                if x.h == ('sum', 'w32') and not c.dead[i] and x.size < 40:
                    z = t.eqz('w32', x)
                    if z.h[0] != 'con' and S.known(oldf, t.inst(t1, z, {})) is False and S.known(F, t.inst(t2, z, {})) is False:
                        nf += S.assume(z, False, ())
                    for n in (2, 4, 8, 16):
                        z = t.rel('w32', 'ltU', x, t.cst('w32', n))
                        if z.h[0] != 'con' and S.known(oldf, t.inst(t1, z, {})) and S.known(F, t.inst(t2, z, {})):
                            nf.append((z, True))
                            break
        c.facts = tuple(dict.fromkeys(nf))
        return t2

    def always(self, c):
        """facts that every visit of a cut point has"""
        return []

    def tests(self, c):
        """what each side tests first after a cut point: candidates for facts there"""
        out = []
        for s, st in ((c.a, self.head_a), (c.b, self.head_b)):
            x = ('next', s)
            for _ in range(24):
                if x[0] != 'next' or callee(x[1]) is not None:
                    break
                x = st((), x[1])
            if x[0] == 'fork' and x[1].h[0] != 'con':
                out.append(x[1])
        return out

    def head_a(self, F, s):
        return S.step(self.A, self.priv, s)

    def head_b(self, F, s):
        return S.step(self.B, self.priv, s)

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

    def way(self, F, x, y, *a):
        """go on with the new fact F[0]: use an equation, split a small range"""
        if not self.wide and not self.eqs:
            return self.go(F, x, y, *a)
        e = not self.eqs and solve(*F[0], True) or solve(*F[0])
        if e and e[1].h[0] == 'con' and (e[0].h[0] == 'ld' or e[0].h[0] == 'bin' and e[0].h[2] == 'and' and self.wide != 2):
            e = None            # as a fact it says more than the terms without it
        if e and (not self.eqs or e[0].h[0] == 'var' or (self.wide == 2 and e[0].h[0] == 'bin' and e[0].h[2] == 'and')):
            memo, u = {}, t.ubd(e[0].h[1], e[0]) if e[0].h[0] == 'bin' else None
            G = [f for f in F[1:]]
            if u is not None and u < 16:
                G.insert(0, (t.node(('rel', e[0].h[1], 'ltU'), 0, e[0], t.cst(e[0].h[1], u + 1)), True))
            G = [(t.repl(*e, z, memo), b) for z, b in G]
            if any(z.h[0] == 'con' and (z.n != 0) != b for z, b in G):
                return ('eq', *e, ('abs',))
            G = sum((S.assume(z, b, ()) for z, b in G if z.h[0] != 'con'), ())
            G = G or ((t.cst('w32', 1), True),)
            return ('eq', *e, self.way(G, substitute(x, e, memo), substitute(y, e, memo), *a))
        z, b = F[0]
        if b and z.h[0] == 'rel' and z.h[2] == 'ltU':
            w, k = z.h[1], t.num(z.h[1], z.kids[1])
            if k is not None and k <= 8:
                return self.split(F, x, y, *a, cs=[t.eq(w, z.kids[0], t.cst(w, j)) for j in range(k)])
        return self.go(F, x, y, *a)

    def split(self, F, x, y, *a, cs, every=None):
        every = every or cs
        cs = [c for c in cs if S.known(F, c) is not False]
        if not cs:              # nothing gets here
            p = ('abs',)
            for c in reversed(every):
                p = ('cs', c, ('abs',), p)
            return p
        c = cs[0]
        p = self.way(S.assume(c, True, F), x, y, *a)
        if S.known(F, c):
            return ('cs', c, p, ('abs',))
        return ('cs', c, p, self.split(S.assume(c, False, F), x, y, *a, cs=cs[1:], every=every))

    def go(self, *a):
        if self.hits is None:
            return self.explore(*a)
        try:
            return self.explore(*a)
        except Budget:
            raise
        except Fail:
            return None

    def high(self, F, x, y):
        """a term y & (2^(w-1) - 2^k) that the facts simplify"""
        for s in (x, y):
            for v in slots(s[1]) if s[0] == 'next' else (s[1],) if s[0] == 'fork' else ():
                for z in t.tops(v):
                    w, a = z.h[1], z.kids[0]
                    if any(not b and u.h == ('rel', w, 'ltS') and u.kids[0] is a and
                           (t.num(w, u.kids[1]) or 0) < 1 << (t.BITS[w] - 1) and t.num(w, u.kids[1]) is not None for u, b in F):
                        k = (1 << (t.BITS[w] - 1)) - t.num(w, z.kids[1])
                        return z, t.sub(w, a, t.binop(w, 'and', a, t.cst(w, k - 1)))
        return None

    def explore(self, F, x, y, sa, sb):
        if time.time() > self.deadline:
            raise Budget('budget')
        n, x = self.settle(self.A, F, x)
        if n:
            return ('a', n, self.explore(F, x, y, sa, sb))
        e = self.wide and self.high(F, x, y)
        if e:
            memo = {}
            return ('eq', *e, self.explore(F, substitute(x, e, memo), substitute(y, e, memo), sa, sb))
        if x[0] == 'fork':
            return ('sa', self.way(S.assume(x[1], True, F), x[2], y, sa, sb),
                    self.way(S.assume(x[1], False, F), x[3], y, sa, sb))
        n, y = self.settle(self.B, F, y)
        if n:
            return ('b', n, self.explore(F, x, y, sa, sb))
        if y[0] == 'fork':
            return ('sb', self.way(S.assume(y[1], True, F), x, y[2], sa, sb),
                    self.way(S.assume(y[1], False, F), x, y[3], sa, sb))
        f = callee(x[1]) if x[0] == 'next' else None
        g = callee(y[1]) if y[0] == 'next' else None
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
        if x[0] == 'next' and sa[0] and pos(x[1]) == self.home.key[0]:
            return ('a', 1, self.explore(F, S.step(self.A, self.priv, x[1]), y, (sa[0] - 1, 0), sb))
        if y[0] == 'next' and sb[0] and pos(y[1]) == self.home.key[1]:
            return ('b', 1, self.explore(F, x, S.step(self.B, self.priv, y[1]), sa, (sb[0] - 1, 0)))
        if x[0] == 'next' and y[0] == 'next':
            return self.wide and self.use(F, x, y, sa, sb) or self.arrive(F, x[1], y[1])
        if x[0] == 'next' or y[0] == 'next':
            if S.absurd(F):
                return ('abs',)
            if (sa if x[0] == 'next' else sb)[1] > 8:
                raise Fail('one side loops alone')
            if x[0] == 'next':
                return ('a', 1, self.explore(F, S.step(self.A, self.priv, x[1]), y, (sa[0], sa[1] + 1), sb))
            return ('b', 1, self.explore(F, x, S.step(self.B, self.priv, y[1]), sa, (sb[0], sb[1] + 1)))
        if x[0] != y[0]:
            return self.stuck(F, 'one side traps')
        k = 1 if x[0] == 'trap' else 2
        if self.wide and x[0] == 'ok' and any(p is not q for p, q in zip(x[1], y[1])):
            for z in x[1] + y[1]:
                for b in t.truths(z):
                    k = S.known(F, b)
                    if k is not None:
                        e = b, t.cst('w32', int(k))
                        return ('eq', *e, self.explore(F, substitute(x, e, {}), substitute(y, e, {}), sa, sb))
        if x[0] == 'ok' and any(p is not q for p, q in zip(x[1], y[1])):
            return self.use(F, x, y, sa, sb) or self.stuck(F, 'result')
        if x[k] is not y[k]:
            raise Fail('memory')
        if x[k + 2] is not y[k + 2]:
            raise Fail('world')
        if not self.same_globals(x[k + 1], y[k + 1]):
            raise Fail('globals')
        return ('fin',)

    def use(self, F, x, y, sa, sb):
        """go on with the value of a load that a fact gives, if one of the states still has the load"""
        for z, b in F:
            e = solve(z, b) if b and z.h[0] == 'rel' and z.h[2] == 'eq' else None
            if e and e[0].h[0] == 'ld' and any(within(e[0], v) for v in terms_of(x) + terms_of(y)):
                memo = {}
                G = [(t.repl(*e, u, memo), c) for u, c in F]
                if any(u.h[0] == 'con' and (u.n != 0) != c for u, c in G):
                    return ('eq', *e, ('abs',))
                G = tuple(f for u, c in G if u.h[0] != 'con' for f in S.assume(u, c, ()))
                return ('eq', *e, self.explore(G, substitute(x, e, memo), substitute(y, e, memo), sa, sb))
        return None

    def stuck(self, F, why):
        """the two ends differ: fine if nothing gets here"""
        if S.absurd(F):
            return ('abs',)
        raise Fail(why)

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
        if self.hits is not None:
            if key == self.home.key:
                self.hits.append((vec, F))
            return None
        c = self.cuts.get(key)
        stable = c is not None
        if c is None:
            c = self.cuts[key] = Cut()
            c.visits, c.key, c.stride, c.entries = 0, key, None if self.wide else (1, 1), []
            c.dead = dead_slots(a) + dead_slots(b)
            c.vec, t1, *_ = join(vec, vec, self.wide, c.dead)
            var = leaves(c.vec)
            inv, memo = inverse(t1, var, c.loose()), {}
            facts = []
            for x, v in F:
                r = mapback(x, inv, memo)
                if r is not None and r.h[0] != 'con':
                    facts += S.assume(r, v, ())
            it = iter(c.vec)
            c.a, c.b = rebuild(a, it), rebuild(b, it)
            c.facts = tuple(dict.fromkeys(facts + self.always(c)))
        if self.home is not c:
            c.entries.append((vec, F))
        th = fit(c.vec, vec)
        memo = {}
        if th is not None:
            keep = tuple((f, v) for f, v in c.facts if S.known(F, t.inst(th, f, memo)) == v)
            if len(keep) != len(c.facts):
                c.facts, stable = keep, False
        else:
            stable = False
            if not hasattr(c, 'a'):
                it = iter(c.vec)
                c.a, c.b = rebuild(a, it), rebuild(b, it)
            th = self.weaken(c, vec, F)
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


def fit(pat, vec):
    """values of the pattern's variables that give `vec`, or None"""
    th = {p.n: x for p, x in zip(pat, vec) if p.h[0] in t.VARS}
    rest = [(p, x) for p, x in zip(pat, vec) if p.h[0] == 'sum']
    more = True
    while more:
        more = False
        for p, x in rest:
            w = p.h[1]
            c, d = tolin(w, p)
            un = [a for a in d if a.h[0] == 'var' and a.n not in th]
            if len(un) != 1 or any(free(a, th) for a in d if a is not un[0]):
                continue
            a, M = un[0], 1 << t.BITS[w]
            c1, d1 = tolin(w, t.sub(w, x, t.inst(th, fromlin(w, c, {b: k for b, k in d.items() if b is not a}), {})))
            k, z = d[a], d[a] & -d[a]
            inv = pow(k // z, -1, M)
            if any(e % z for e in (c1, *d1.values())):
                return None

            def part(e):
                e = e * inv % M
                return (e if e < M // 2 else e - M) // z % M
            th[a.n] = fromlin(w, part(c1), {b: part(e) for b, e in d1.items()})
            more = True
    memo = {}
    return th if all(t.inst(th, p, memo) is x for p, x in zip(pat, vec)) else None


def leaves(l):
    """the variables of some terms, by number"""
    out, todo, seen = {}, list(l), set()
    while todo:
        x = todo.pop()
        if x in seen:
            continue
        seen.add(x)
        if x.h[0] in t.VARS:
            out[x.n] = x
        todo += x.kids
    return out


def free(x, th):
    return any(y.h[0] in t.VARS and y.n not in th for y in parts(x))


def reads(terms):
    """how many different loads and stores the terms hold"""
    out, seen, todo = set(), set(), list(terms)
    while todo:
        x = todo.pop()
        if x in seen:
            continue
        seen.add(x)
        if x.h[0] == 'ld':
            out.add((x.h, x.n, x.kids[1]))
            todo.append(x.kids[1])
            continue
        if x.h[0] == 'ov':
            todo.append(x.kids[0])
            continue
        if x.h[0] == 'sto':
            out.add((x.h, x.n, x.kids[1]))
        todo += x.kids
    return len(out)


def ratio(old, new, k, dead=None):
    """how many laps of each side make one common lap, from the constant steps of equal slots"""
    votes = {}
    d = []
    for x, y in zip(old, new):
        w = INT.get(sort(x))
        z = t.num(w, t.sub(w, y, x)) if w and sort(y) == sort(x) else None
        d.append(None if not z else (w, z - (1 << t.BITS[w]) if z >> (t.BITS[w] - 1) else z))
    for i in range(k):
        for j in range(k, len(old)):
            if d[i] and d[j]:
                same = d[i][0] == d[j][0] and t.num(d[i][0], t.sub(d[i][0], old[i], old[j])) is not None
                p, q = (d[i][1], d[j][1]) if same else (abs(d[i][1]), abs(d[j][1]))
                if q % p == 0 and 1 <= q // p <= 16:
                    r = (q // p, 1)
                elif p % q == 0 and 1 <= p // q <= 16:
                    r = (1, p // q)
                else:
                    continue
                votes[r] = votes.get(r, 0) + (1000 if same else 1)
    if votes.get((1, 1), 0) >= 1000:
        return 1, 1
    if dead:
        p, q = (reads([x for x, d in zip(new[u:v], dead[u:v]) if not d]) for u, v in ((0, k), (k, len(old))))
        if p and q and max(p, q) % min(p, q) == 0 and max(p, q) // min(p, q) <= 16:
            r = (q // p, 1) if q >= p else (1, p // q)
            votes[r] = votes.get(r, 0) + 100
    return max(votes, key=votes.get, default=(1, 1))


def substitute(s, e, memo):
    """an outcome with one term put for another"""
    def f(v):
        return t.repl(*e, v, memo)
    if s[0] == 'fork':
        return ('fork', f(s[1]), substitute(s[2], e, memo), substitute(s[3], e, memo))
    if s[0] == 'next':
        return ('next', rebuild(s[1], iter([f(v) for v in slots(s[1])])))
    if s[0] == 'bad':
        return s
    return (s[0],) + tuple(tuple(map(f, z)) if isinstance(z, tuple) else f(z) for z in s[1:])


def terms_of(o):
    """the terms of an outcome"""
    if o[0] == 'next':
        return slots(o[1])
    if o[0] == 'fork':
        return [o[1]]
    return [v for z in o[1:] for v in (z if isinstance(z, tuple) else (z,))] if o[0] in ('ok', 'trap') else []


def parts(x):
    """the different subterms of `x`; terms share structure, so a walk without a memory can take exponential time"""
    seen, todo = {x}, [x]
    while todo:
        y = todo.pop()
        yield y
        for k in y.kids:
            if k not in seen:
                seen.add(k)
                todo.append(k)


def holds(x, head):
    return any(y.h[0] == head for y in parts(x))


def within(a, x):
    """does the term `a` occur in `x`?"""
    return a.size <= x.size and any(y is a for y in parts(x))


def solve(x, v, only=False):
    """the fact `x` = `v` as an equation atom = term, when it is one; `only`: the atom is a variable"""
    if x.h[0] != 'rel' or x.h[2] != 'eq' or not v:
        return None
    w, s = x.h[1], x.kids[0]
    m, best = (1 << t.BITS[w]) - 1, None
    c, d = tolin(w, s)
    for a, k in d.items():
        if k in (1, m) and (not only or a.h[0] == 'var') and (best is None or (a.size, a.n) > (best[0].size, best[0].n)) and not any(within(a, b) for b in d if b is not a):
            best = a, k
    if best is None or t.ty(best[0]) != t.WTY[w]:
        return None
    a, k = best
    rest = t.sub(w, s, t.scale(w, k, a)) if len(d) > 1 or c else t.cst(w, 0)
    return a, t.scale(w, m, rest) if k == 1 else rest


def constant(T, init):
    if len(init) == 1 and init[0][0] in ('i32.const', 'i64.const'):
        return t.cst('w32' if T == 'i32' else 'w64', init[0][1])
    return None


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


def prove_pair(A, B, f, g, seconds=4, wide=(0, 1, 2)):
    """a certificate, or the reason why there is none, over the three descriptions of the globals"""
    why = {}
    priv = reaches_indirect(A, f) or reaches_indirect(B, g)
    for z, mode in itertools.product(wide, MODES):
        restart()
        try:
            P = Prover(A, B, mode, seconds)
            P.priv, P.wide = priv, z
            pairs, cuts = P.prove(f, g)
            return P, pairs, cuts, why
        except Fail as e:
            why[mode + ('', ' wide', ' laps')[z]] = str(e)
        except RecursionError:
            why[mode + ('', ' wide', ' laps')[z]] = 'recursion limit'
    return None, None, None, why
