"""Certificates of class S3: the first build keeps locals in its stack frame. Untrusted.

The memory of the first build is a term `ov K m f s`: the bytes of `f` in the `K` bytes below the
stack pointer `s`, and those of `m`, the memory of the program, everywhere else. A load or store
at a constant distance below `s` works on `f`, one through another pointer on `m`. For the
second kind the certificate needs that the second build made an access there before: the
theorem assumes that no access of the second build falls into the frame.
"""
import itertools
from . import terms as t
from . import step as S
from . import search as X
from .search import Fail, Budget


class Relayout(Fail):
    """the frame has a slot that the layout does not have"""


W = 'w32'
TOP = 1 << 32


def dist(a, off, s):
    """how far below the stack pointer the address is"""
    n = t.num(W, t.sub(W, a, s))
    return None if n is None or n < TOP - 4096 else TOP - n - off


def reaches(a, off, sz, s, K):
    """does an access of `sz` bytes at a+off touch the `K` bytes below `s`? None if the distance is not a constant"""
    n = t.num(W, t.sub(W, a, s))
    if n is None:
        return None
    lo = t.signed(W, n) + off
    return lo < 0 and lo + sz > -K


def of_stack(a, s, K):
    """is the address `a` built from the stack pointer `s`, or from a constant in the `K` bytes below it?
    A loaded value counts as one of the program"""
    names = {x.n for x in X.leaves([s]).values()} | {1190, 1191}
    c = t.num(W, s)
    seen, todo = {a}, [a]
    while todo:
        x = todo.pop()
        if x.h[0] == 'var' and x.n in names or c is not None and x.h == ('con', W) and c - K <= x.n < c:
            return True
        if x.h[0] not in t.MEMS and x.h[0] not in ('ld', 'rval', 'rglob'):
            for k in x.kids:
                if k not in seen:
                    seen.add(k)
                    todo.append(k)
    return False


def covers(a, off, sz, b, n, m):
    """does the range b+n (length m) lie inside a+off (length sz)?"""
    if a is b:
        return off <= n and n + m <= off + sz
    x, y = t.num(W, a), t.num(W, b)
    return x is not None and y is not None and x + off <= y + n and y + n + m <= x + off + sz


def drop(a, off, sz, f):
    """the memory without the stores that a store of `sz` bytes at a+off covers"""
    if f.h[0] != 'sto':
        return f
    r = drop(a, off, sz, f.kids[0])
    return r if covers(a, off, sz, f.kids[1], f.n, t.SSZ[f.h[1]]) else t.node(f.h, f.n, r, *f.kids[1:])


def is_sep(x):
    return x.h == ('sep',)


class FrameProver(X.Prover):
    def __init__(self, A, B, mode, seconds, lay, K, dbg=False, sp=None):
        super().__init__(A, B, mode, seconds)
        self.lay, self.K, self.dbg = lay, K, dbg
        self.spi = 0
        if sp is not None:
            self.spi = max(len(self.ga), len(self.gb))
        else:
            if not self.ga or t.ty(self.ga[0]) != 'i32':
                raise Fail('no stack pointer')
            sp = self.ea[0]
        self.sp, self.eqs = sp, True
        self.gone = set()       # functions of the first build that a script leaves as never returning

    def entry_facts(self):
        m, z = t.leaf(('vmem',), 1000), t.cst(W, 0)
        F = ((t.inb(m, z, self.min), True),) if self.min else ()
        F = ((t.inb(m, self.sp, 0), True),) + F
        return F

    def start(self, M, f, gs):
        s = super().start(M, f, gs)
        if M is not self.A or self.done_a:
            return s
        self.done_a = True
        f, a = s.mem, t.sub(W, self.sp, t.cst(W, self.K))
        for op, d in reversed(self.lay):
            lop = op + 'u' if '_' in op else op
            f = t.store(op, self.K - d, f, a, t.skip(lop, self.K - d, a, s.mem))
        return s._replace(mem=t.node(('ov',), self.K, s.mem, f, self.sp))

    def run_pair(self, p):
        self.done_a, self.cs = False, self.sp
        return super().run_pair(p)

    def begin(self, c):
        if c.a.mem.h != ('ov',):
            raise Fail('store through a pointer that the second build did not use')
        self.cs = c.a.mem.kids[2]
        F, y = self.step_b(c.facts, c.b)
        return F, self.step_a(F, c.a), y

    # ---- steps

    def step_a(self, F, s):
        """a step of the first build; loads and stores work on one part of the memory"""
        code, pc = s.fr.code
        if pc >= len(code) or code[pc][0] not in ('load', 'store') or s.mem.h != ('ov',):
            return S.step(self.A, self.priv, s)
        i, (m, f, sp), stk = code[pc], s.mem.kids, s.fr.stack
        op, off, store = i[1], i[3], i[0] == 'store'
        a, sz = stk[1] if store else stk[0], t.SSZ[op] if store else t.lsz(op)
        d = dist(a, off, sp)

        def go(stk, mem):
            return ('next', s._replace(fr=s.fr._replace(code=(code, pc + 1), stack=stk), mem=mem))
        if d is not None and sz <= d:
            if d + off > self.K:
                raise Relayout('depth', d + off)
            fp = t.sub(W, sp, t.cst(W, self.K))
            if store:
                return go(stk[2:], t.node(('ov',), s.mem.n, m, self.put(op, d, f, fp, stk[0]), sp))
            return go((t.load(op, self.K - d, fp, f),) + stk[1:], s.mem)
        b, o = t.place(a, off)
        if S.known(F, t.inb(m, b, o + sz)) and self.apart(F, b, o, sz):
            if store:
                return go(stk[2:], t.node(('ov',), s.mem.n, t.store(op, off, m, a, stk[0]), f, sp))
            return go((t.load(op, off, a, m),) + stk[1:], s.mem)
        return S.step(self.A, self.priv, s)

    def always(self, c):
        if c.a.mem.h != ('ov',):
            raise Fail('store through a pointer that the second build did not use')
        m, f, s = c.a.mem.kids
        return [(t.inb(m, s, 0), True), (t.inb(f, s, 0), True)]

    def head_a(self, F, s):
        return self.step_a(self.frame_facts(s), s)

    def frame_facts(self, s):
        return ()

    def apart(self, F, b, o, sz):
        return any(is_sep(q) and q.kids[1] is b and q.n <= o and o + sz <= q.n + q.kids[2].n and
                   S.known(F, t.inb(q.kids[0], b, q.n + q.kids[2].n)) for q, _ in F)

    def put(self, op, d, f, fp, v):
        """store into the frame, in place of the last store to the same slot"""
        a, off = t.place(fp, self.K - d)

        def go(f):
            if f.h[0] != 'sto':
                return None
            if f.h[1] == op and f.kids[1] is a and f.n == off:
                return t.store(op, off, f.kids[0], a, v)
            if t.apart(a, off, t.SSZ[op], f.kids[1], f.n, t.SSZ[f.h[1]]):
                r = go(f.kids[0])
                return None if r is None else t.node(f.h, f.n, r, *f.kids[1:])
            return None
        r = go(f)
        if r is None:
            if all(d - t.SSZ[op] >= e or e - t.SSZ[p] >= d for p, e in self.lay):
                self.new.append((op, d))
            return t.store(op, off, drop(a, off, t.SSZ[op], f), a, v)
        return r

    def step_b(self, F, s):
        """a step of the second build; what it reads or writes is outside the frame"""
        code, pc = s.fr.code
        if pc < len(code) and code[pc][0] in ('load', 'store'):
            i, stk = code[pc], s.fr.stack
            op, off, store = i[1], i[3], i[0] == 'store'
            a, sz = stk[1] if store else stk[0], t.SSZ[op] if store else t.lsz(op)
            if reaches(a, off, sz, self.cs, self.K):
                raise Fail('the second build has a frame')
            b, o = t.place(a, off)
            q = t.sep(s.mem, b, o, t.cst(W, sz))
            if (q, True) not in F:
                F = F + ((q, True),)
        elif pc < len(code) and code[pc][0] in ('global.get', 'global.set') and self.gb[code[pc][1]] is self.sp:
            raise Fail('the second build has a frame')
        return F, S.step(self.B, self.priv, s)

    def settle2(self, F, x, side):
        n = 0
        while True:
            x = S.reduce(F, x)
            if x[0] == 'bad':
                raise Fail(x[1])
            if x[0] != 'next' or X.at_loop(x[1]):
                return n, F, x
            f = X.callee(x[1])
            if f is not None:
                if self.dbg and f in (self.A if side == 'a' else self.B).never:
                    return n, F, x
                M, rec = (self.A, self.recA) if side == 'a' else (self.B, self.recB)
                if f < M.nimp or len(x[1].up) > 12 or (f in rec and X.active(M, x[1], f)):
                    raise Fail('recursive call without a partner')
            if side == 'a':
                x = self.step_a(F, x[1])
            else:
                F, x = self.step_b(F, x[1])
            n += 1
            self.left -= 1
            if self.left < 0 or (n % 64 == 0 and X.time.time() > self.deadline):
                raise Budget('budget')

    def run_cut(self, c):
        if self.wide:
            self.refine(c)
        self.home, p, q = c, *(c.stride or (1, 1))
        try:
            return ('b', 1, ('a', 1, self.explore(*self.begin(c), (p - 1, 0), (q - 1, 0))))
        finally:
            self.home = None

    def explore(self, F, x, y, sa, sb):
        if X.time.time() > self.deadline:
            raise Budget('budget')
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
            if (sa if x[0] == 'next' else sb)[1] > 8:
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
        if x[k].h != ('ov',) or x[k].kids[0] is not y[k]:
            raise Fail('memory')
        if x[k + 2] is not y[k + 2]:
            raise Fail('world')
        ga = x[k + 1]
        if x[0] == 'trap' and self.spi < len(self.ga) and self.ga[self.spi].h[0] == 'var':
            ga = ga[:self.spi] + (x[k].kids[2],) + ga[self.spi + 1:]
        if not self.same_globals(ga, y[k + 1]):
            raise Fail('globals')
        return ('fin',)

    def panics(self, M, x):
        return self.dbg and x[0] == 'next' and X.callee(x[1]) in M.never

    def choose(self, F, x, y, sa, sb, terms):
        """decide a selection inside one of the terms, by the facts or by cases"""
        for z in terms:
            for c in t.choices(z):
                k = S.known(F, c)
                if k is not None:
                    e = c, t.cst(W, int(k))
                    return ('tv', c, self.explore(F, X.substitute(x, e, {}), X.substitute(y, e, {}), sa, sb))
                return ('cs', c, self.go(S.assume(c, True, F), x, y, sa, sb), self.go(S.assume(c, False, F), x, y, sa, sb))
        return None

    def settled(self, F, x, y):
        """a 0/1 term inside the two states that the facts decide"""
        if not F:
            return None
        seen = set()
        for s in (x, y):
            for v in X.slots(s[1]) if s[0] == 'next' else (*(s[1] if s[0] == 'ok' else ()), *X.mem_slots(s[1 if s[0] == 'trap' else 2])):
                for b in t.truths(v):
                    if b not in seen:
                        seen.add(b)
                        k = S.known(F, b)
                        if k is not None:
                            return b, t.cst(W, int(k))
        return None


def widen(lay, new):
    """the layout with new slots; where slots meet, the first one stays"""
    out = list(lay)
    for op, d in new:
        if all(d - t.SSZ[op] >= e or e - t.SSZ[p] >= d for p, e in out):
            out.append((op, d))
    return sorted(out, key=lambda x: -x[1])


def one_mode(A, B, f, g, mode, seconds, wide, dbg, frame=True):
    """search with a layout that grows until every slot is known; without `frame` there is none"""
    lay, K = [], 0
    for _ in range(24):
        X.restart()
        P = FrameProver(A, B, mode, seconds, lay, K, dbg, None if frame else t.cst(W, 0))
        P.priv, P.wide, P.new = X.reaches_indirect(A, f) or X.reaches_indirect(B, g), wide, []
        try:
            pairs, cuts = P.prove(f, g)
            if P.new:
                raise Relayout('slot')
            return P, pairs, cuts
        except Relayout as e:
            if not frame:
                raise Fail('needs a frame')
            if e.args[0] == 'depth':
                K = max(K, (e.args[1] + 15) & ~15)
            elif widen(lay, P.new) == lay:
                raise Fail('no layout')
            lay = widen(lay, P.new)
    raise Fail('no layout')


def prove_frame(A, B, f, g, seconds=4, wide=(0, 2, 1), dbg=False):
    why = {}
    for z, mode in itertools.product(wide, X.MODES):
        try:
            try:
                r = one_mode(A, B, f, g, mode, seconds, z, dbg)
            except Fail as e:
                if str(e) != 'no stack pointer':
                    raise
                r = None
            if r is None or (r[0].K == 0 and mode == 'any'):
                r = one_mode(A, B, f, g, mode, seconds, z, dbg, frame=False)
            return (*r, why)
        except Fail as e:
            why[mode + ('', ' wide', ' laps')[z]] = str(e)
        except RecursionError:
            why[mode + ('', ' wide', ' laps')[z]] = 'recursion limit'
    return None, None, None, why
