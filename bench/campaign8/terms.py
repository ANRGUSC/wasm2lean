"""Symbolic terms, simplified exactly as `lean/Wasm2Lean/Sim/Term.lean` simplifies them.

The search proposes certificates in terms of these functions and Lean recomputes everything.
A difference between the two files can only make a certificate fail.
"""
from functools import lru_cache

BITS = {'w32': 32, 'w64': 64}
WTY = {'w32': 'i32', 'w64': 'i64'}
BINOPS = ['add', 'sub', 'mul', 'divS', 'divU', 'remS', 'remU', 'and', 'or', 'xor', 'shl', 'shrS', 'shrU', 'rotl', 'rotr']
RELOPS = ['eq', 'ne', 'ltS', 'ltU', 'gtS', 'gtU', 'leS', 'leU', 'geS', 'geU']
UNOPS = ['clz', 'ctz', 'popcnt', 'ext8s', 'ext16s', 'ext32s']
CVTOPS = ['wrapI64', 'extendI32S', 'extendI32U', 'i32ReinterpretF32', 'i64ReinterpretF64', 'f32ReinterpretI32', 'f64ReinterpretI64']
LOADOPS = ['i32', 'i64', 'f32', 'f64', 'i32_8s', 'i32_8u', 'i32_16s', 'i32_16u', 'i64_8s', 'i64_8u', 'i64_16s', 'i64_16u', 'i64_32s', 'i64_32u']
STOREOPS = ['i32', 'i64', 'f32', 'f64', 'i32_8', 'i32_16', 'i64_8', 'i64_16', 'i64_32']
RANK = {'nil': 0, 'con': 1, 'cf32': 2, 'cf64': 3, 'var': 4, 'vmem': 5, 'vworld': 6, 'sum': 7, 'not': 8, 'sel': 9,
        'f1': 10, 'f2': 11, 'fdom': 12, 'ovf': 13, 'inb': 14, 'inbn': 15, 'fill': 16, 'copy': 17, 'msz': 18,
        'grok': 19, 'grow': 20, 'cons': 21, 'pair': 22, 'call': 23, 'host': 24, 'rval': 25, 'rmem': 26,
        'rglob': 27, 'rworld': 28, 'as': 29, 'asm': 30, 'ov': 31, 'sep': 32, 'os': 33, 'top': 34}
CVTTY = dict(zip(CVTOPS, ['i32', 'i64', 'i64', 'i32', 'i64', 'f32', 'f64']))


def rank(h):
    k = h[0]
    if k == 'bin':
        return 100 + BINOPS.index(h[2])
    if k == 'rel':
        return 120 + RELOPS.index(h[2])
    if k == 'un':
        return 140 + UNOPS.index(h[2])
    if k == 'cvt':
        return 150 + CVTOPS.index(h[1])
    if k == 'ld':
        return 160 + LOADOPS.index(h[1])
    if k == 'sto':
        return 180 + STOREOPS.index(h[1])
    return RANK[k]


class T:
    """an interned term; `kids` is empty for a leaf"""
    __slots__ = ('h', 'n', 'kids', 'rank', 'size', 'id')

    def __repr__(self):
        return show(self)


_table = {}


def reset():
    _table.clear()
    cmp.cache_clear()
    tops.cache_clear()
    truths.cache_clear()
    choices.cache_clear()


def _mk(h, n, kids):
    key = (h, n) + tuple(map(id, kids))
    t = _table.get(key)
    if t is None:
        t = T()
        t.h, t.n, t.kids, t.rank = h, n, kids, rank(h)
        t.size = 1 + sum(k.size for k in kids)
        t.id = len(_table)
        _table[key] = t
    return t


def leaf(h, n=0):
    return _mk(h, n, ())


def nil():
    return leaf(('nil',))


def node(h, n, a, b=None, c=None):
    z = nil()
    return _mk(h, n, (a, b or z, c or z))


def cN(a, b):
    return 0 if a < b else 1 if a == b else 2


@lru_cache(maxsize=None)
def cmp(a, b):
    if a is b:
        return 1
    if not a.kids:
        if b.kids:
            return 0
        r = cN(a.rank, b.rank)
        return cN(a.n, b.n) if r == 1 else r
    if not b.kids:
        return 2
    r = cN(a.rank, b.rank)
    if r != 1:
        return r
    r = cN(a.n, b.n)
    if r != 1:
        return r
    for x, y in zip(a.kids, b.kids):
        r = cmp(x, y)
        if r != 1:
            return r
    return 1


def ftype(o):
    k = o[0]
    if k == 'rel':
        return 'i32'
    if k in ('un', 'bin', 'convert'):
        return 'f32' if o[1] == 'w32' else 'f64'
    if k in ('trunc', 'truncSat'):
        return WTY[o[1]]
    return 'f32' if k == 'demote' else 'f64'


def ty(t):
    h = t.h
    k = h[0]
    if k == 'con' or k in ('sum', 'bin', 'un'):
        return WTY[h[1]]
    if k == 'cf32':
        return 'f32'
    if k == 'cf64':
        return 'f64'
    if k in ('var', 'rval', 'rglob', 'as'):
        return h[1]
    if k in ('rel', 'not', 'fdom', 'ovf', 'inb', 'inbn', 'grok', 'msz'):
        return 'i32'
    if k == 'cvt':
        return CVTTY[h[1]]
    if k in ('f1', 'f2'):
        return ftype(h[1])
    if k == 'ld':
        return h[1].split('_')[0]
    if k == 'sel':
        a, b = ty(t.kids[1]), ty(t.kids[2])
        return a if a == b else None
    return None


def cst(w, n):
    return leaf(('con', w), n % (1 << BITS[w]))


def num(w, t):
    return t.n if t.h == ('con', w) else None


def is_sum(w, t):
    return t.h == ('sum', w)


def term(w, k, a, rest):
    k %= 1 << BITS[w]
    return rest if k == 0 else node(('sum', w), k, a, rest)


def to_sum(w, t):
    return t if is_sum(w, t) or num(w, t) is not None else node(('sum', w), 1, t, leaf(('con', w), 0))


def add_s(w, a, b):
    """merge two sums in the order of `cmp`"""
    out = []
    while True:
        sa, sb = is_sum(w, a), is_sum(w, b)
        if sa and sb:
            t, u = a.kids[0], b.kids[0]
            if t is u:
                out.append((a.n + b.n, t))
                a, b = a.kids[1], b.kids[1]
            elif cmp(t, u) == 0:
                out.append((a.n, t))
                a = a.kids[1]
            else:
                out.append((b.n, u))
                b = b.kids[1]
        elif sa:
            out.append((a.n, a.kids[0]))
            a = a.kids[1]
        elif sb:
            out.append((b.n, b.kids[0]))
            b = b.kids[1]
        else:
            r = cst(w, a.n + b.n)
            break
    for k, t in reversed(out):
        r = term(w, k, t, r)
    return r


def scale_s(w, c, t):
    if is_sum(w, t):
        return term(w, c * t.n, t.kids[0], scale_s(w, c, t.kids[1]))
    return cst(w, c * t.n)


def guard(w, a):
    return a if ty(a) == WTY[w] else node(('sum', w), 1, a, leaf(('con', w), 0))


def close(w, t):
    if is_sum(w, t) and t.n == 1 and num(w, t.kids[1]) == 0:
        t = t.kids[0]
    return t if ty(t) == WTY[w] else node(('sum', w), 1, t, leaf(('con', w), 0))


def add(w, a, b):
    return close(w, add_s(w, to_sum(w, a), to_sum(w, b)))


def scale(w, c, a):
    return close(w, scale_s(w, c, to_sum(w, a)))


def sub(w, a, b):
    return close(w, add_s(w, to_sum(w, a), scale_s(w, (1 << BITS[w]) - 1, to_sum(w, b))))


def product(w, x, y):
    if cmp(x, y) == 2:
        x, y = y, x
    return node(('sum', w), 1, node(('bin', w, 'mul'), 0, x, y), leaf(('con', w), 0))


def mul_s(w, x, t):
    """one factor times a sum"""
    if is_sum(w, t):
        return add_s(w, scale_s(w, t.n, product(w, x, t.kids[0])), mul_s(w, x, t.kids[1]))
    return scale_s(w, t.n, to_sum(w, x))


def mul2(w, a, b):
    if is_sum(w, a):
        return add_s(w, scale_s(w, a.n, mul_s(w, a.kids[0], b)), mul2(w, a.kids[1], b))
    return scale_s(w, a.n, b)


def width(w, t):
    n = 0
    while is_sum(w, t):
        n, t = n + 1, t.kids[1]
    return max(1, n + (num(w, t) not in (0, None)))


def mul(w, a, b):
    return close(w, mul2(w, to_sum(w, a), to_sum(w, b)))


BOOLS = ('rel', 'not', 'inb', 'inbn', 'fdom', 'grok', 'ovf')


def is_bool(t):
    return t.h[0] in BOOLS or (t.h == ('con', 'w32') and t.n in (0, 1))


def Not(t):
    if t.h == ('con', 'w32'):
        return cst('w32', 1 if t.n % (1 << 32) == 0 else 0)
    if t.h == ('not',) and is_bool(t.kids[0]):
        return t.kids[0]
    return node(('not',), 0, t) if is_bool(t) else zero('w32', t)


def nz(t):
    return t if is_bool(t) else Not(Not(t))


def eqz(w, t):
    n = num(w, t)
    if n is not None:
        return cst('w32', 1 if n % (1 << BITS[w]) == 0 else 0)
    if is_bool(t) and w == 'w32':
        return Not(t)
    if w == 'w64' and t.h in (('cvt', 'extendI32U'), ('cvt', 'extendI32S')):
        return eqz('w32', t.kids[0])
    if t.h[0] == 'ld' and t.h[1][-1] == 's' and t.h[1][:3] == WTY[w]:
        return zero(w, node(('ld', t.h[1][:-1] + 'u'), t.n, *t.kids[:2]))
    if t.h == ('bin', w, 'shrU'):
        k = num(w, t.kids[1])
        if k is not None and k < BITS[w]:
            return node(('rel', w, 'ltU'), 0, t.kids[0], cst(w, 1 << k))
    if t.h == ('bin', w, 'divU'):
        k = num(w, t.kids[1])
        if k is not None and 0 < k < 1 << BITS[w]:
            return node(('rel', w, 'ltU'), 0, t.kids[0], t.kids[1])
    if t.h == ('sum', w):
        return zero(w, plain_eq(w, t))
    return zero(w, t)


def odd(w, t):
    """is `t` a sum of multiples of 2^k and a constant that is not one?"""
    z = 1 << BITS[w]
    if not is_sum(w, t):
        return False
    while is_sum(w, t):
        z = min(z, t.n & -t.n)
        t = t.kids[1]
    c = num(w, t)
    return c is not None and c % z != 0


def low_atom(w, t):
    """the first summand y & m with coefficient 1 or -1 and a mask of low bits"""
    M = 1 << BITS[w]
    while is_sum(w, t):
        x = t.kids[0]
        if t.n in (1, M - 1) and x.h == ('bin', w, 'and'):
            m = num(w, x.kids[1])
            if m is not None and m & (m + 1) == 0 and m + 1 < M:
                return t.n, x, x.kids[0], m
        t = t.kids[1]
    return None


def off(w, t):
    """is `t` never 0 because y & (2^k - 1) and y differ by a multiple of 2^k?"""
    r = low_atom(w, t)
    if r is None:
        return False
    m = r[3]
    c = num(w, strip(w, m + 1, t))
    return c is not None and c % (m + 1) != 0


def zero(w, t):
    if odd(w, t) or off(w, t):
        return cst('w32', 0)
    r = low(w, t)
    if r is not None:
        return node(('rel', w, 'ltU'), 0, r[0], cst(w, r[1]))
    return node(('rel', w, 'eq'), 0, t, leaf(('con', w), 0))


def peel(w, z, x):
    """y for y & (2^k - 1), the same modulo z"""
    if x.h == ('bin', w, 'and'):
        m = num(w, x.kids[1])
        if m is not None and m & (m + 1) == 0 and m + 1 < 1 << BITS[w] and (m + 1) % z == 0:
            return x.kids[0]
    return x


def unlow(w, z, t):
    """the sum `t` modulo z, with y in place of y & (2^k - 1)"""
    out, s = [], t
    while is_sum(w, s):
        out.append((s.n, s.kids[0], peel(w, z, s.kids[0])))
        s = s.kids[1]
    if all(x is y for _, x, y in out):
        return t
    for k, _, y in reversed(out):
        s = add(w, scale(w, k, y), s)
    return to_sum(w, s)


def strip(w, z, t):
    """the sum `t` without its multiples of `z`"""
    out, s = [], unlow(w, z, t)
    while is_sum(w, s):
        if s.n % z:
            out.append(s)
        s = s.kids[1]
    r = cst(w, s.n % z)
    for x in reversed(out):
        r = node(('sum', w), x.n, x.kids[0], r)
    return close(w, r)


def low(w, t):
    """(s, 2^k) if `t` is s - (s & (2^k - 1)) or its negation"""
    u, M = t, 1 << BITS[w]
    while is_sum(w, u):
        x = u.kids[0]
        if u.n in (1, M - 1) and x.h == ('bin', w, 'and'):
            m = num(w, x.kids[1])
            if m is not None and m & (m + 1) == 0 and m + 1 < M:
                s = add(w, t, x) if u.n == M - 1 else sub(w, x, t)
                return (s, m + 1) if binop(w, 'and', s, x.kids[1]) is x else None
        u = u.kids[1]
    return None


def eq(w, a, b):
    d = sub(w, a, b)
    lead = d.n if is_sum(w, d) else 0
    return eqz(w, scale(w, (1 << BITS[w]) - 1, d) if lead >= 1 << (BITS[w] - 1) else d)


def signed(w, x):
    return x - (1 << BITS[w]) if x >> (BITS[w] - 1) & 1 else x


def lt(w, op, a, b):
    if op == 'ltS':
        u, v = ubd(w, a), ubd(w, b)
        if u is not None and v is not None and u < 1 << (BITS[w] - 1) and v < 1 << (BITS[w] - 1):
            op = 'ltU'
            if num(w, b) == 0:
                return cst('w32', 0)
    x, y = num(w, a), num(w, b)
    if x is not None and y is not None:
        return cst('w32', int(x < y if op == 'ltU' else signed(w, x) < signed(w, y)))
    if op == 'ltU' and y == 1:
        return eqz(w, a)
    if op == 'ltU' and y is not None and y < 1 << BITS[w]:
        u = ubd(w, a)
        if u is not None and u < y:
            return cst('w32', 1)
        if a.h == ('bin', w, 'divU'):
            c = num(w, a.kids[1])
            if c is not None and 0 < c * y < 1 << BITS[w]:
                return node(('rel', w, op), 0, a.kids[0], cst(w, c * y))
    if x is not None and x != (1 << (BITS[w] - (op == 'ltS'))) - 1:
        # c < b is the negation of b < c + 1
        return Not(lt(w, op, b, cst(w, x + 1)))
    return node(('rel', w, op), 0, a, b)


def rel(w, op, a, b):
    if op == 'eq':
        return eq(w, a, b)
    if op == 'ne':
        return Not(eq(w, a, b))
    s = op[-1]
    if op[:2] == 'lt':
        return lt(w, op, a, b)
    if op[:2] == 'gt':
        return lt(w, 'lt' + s, b, a)
    if op[:2] == 'le':
        return Not(lt(w, 'lt' + s, b, a))
    return Not(lt(w, 'lt' + s, a, b))


def ubd(w, t):
    if t.h == ('con', w):
        return t.n
    if not t.kids:
        return None
    if is_bool(t) and w == 'w32':
        return 1
    if t.h[0] == 'ld' and t.h[1] in ('i32_8u', 'i32_16u', 'i64_8u', 'i64_16u'):
        if ty(t) == WTY[w]:
            return 255 if '8u' in t.h[1] else 65535
        return None
    if t.h[0] == 'ld' and t.h[1] == 'i64_32u':
        return (1 << 32) - 1 if w == 'w64' else None
    if t.h == ('cvt', 'extendI32U'):
        if w != 'w64':
            return None
        u = ubd('w32', t.kids[0])
        return (1 << 32) - 1 if u is None else u
    if t.h == ('sum', w):
        a, b = ubd(w, t.kids[0]), ubd(w, t.kids[1])
        return t.n * a + b if a is not None and b is not None and t.n * a + b < 1 << BITS[w] else None
    if t.h[0] != 'bin' or t.h[1] != w:
        return None
    op, a, b = t.h[2], t.kids[0], num(w, t.kids[1])
    if op == 'and':
        return b
    if op == 'remU':
        return b - 1 if b is not None and 0 < b < 1 << BITS[w] else None
    if op in ('shrU', 'divU'):
        if b is None or not (0 < b < BITS[w] if op == 'shrU' else 0 < b < 1 << BITS[w]):
            return None
        u, b = ubd(w, a), 1 << b if op == 'shrU' else b
        return ((1 << BITS[w]) - 1 if u is None else u) // b
    if op in ('or', 'xor'):
        u, v = ubd(w, a), ubd(w, t.kids[1])
        return None if u is None or v is None else (2 << max(u, v, 1).bit_length() - 1) - 1
    return None


def small(w, a, b):
    m, u = num(w, b), ubd(w, a)
    return m is not None and u is not None and u <= m and m & (m + 1) == 0


def fold(w, op, x, y):
    n = BITS[w]
    s = y % n
    if op == 'mul':
        return x * y
    if op == 'and':
        return x & y
    if op == 'or':
        return x | y
    if op == 'xor':
        return x ^ y
    if op == 'shl':
        return x << s
    if op == 'shrU':
        return x >> s
    if op == 'shrS':
        return signed(w, x) >> s
    if op == 'rotl':
        return x << s | x >> (n - s) % n if s else x
    return x >> s | x << (n - s) if s else x


def signed_of(w, x, k):
    """is `x` a load of `k` bits that is extended to width `w`?"""
    return x.h[0] == 'ld' and x.h[1][:3] == WTY[w] and x.h[1][-1] in 'su' and 8 * lsz(x.h[1]) == k


def unsigned(x):
    return node(('ld', x.h[1][:-1] + 'u'), x.n, *x.kids[:2])


def plain_eq(w, t):
    """`t` = 0 for a difference of loads with a sign: the same without the sign"""
    if t.h != ('sum', w) or t.kids[0].h[0] != 'ld' or t.kids[0].h[1][-1] != 's' or t.kids[0].h[1][:3] != WTY[w]:
        return t
    x, r, M = t.kids[0], t.kids[1], 1 << BITS[w]
    k = 8 * lsz(x.h[1])
    if t.n not in (1, M - 1):
        return t
    c = num(w, r)
    if c is not None:
        v = (M - c) % M if t.n == 1 else c % M
        y = v % (1 << k)
        return node(t.h, 1, unsigned(x), cst(w, M - y)) if v == (y if y < 1 << (k - 1) else y + M - (1 << k)) else t
    if r.h == ('sum', w) and r.n == (M - t.n) % M and num(w, r.kids[1]) == 0 and r.kids[0].h == x.h:
        return node(t.h, t.n, unsigned(x), node(r.h, r.n, unsigned(r.kids[0]), r.kids[1]))
    return t


def ovf(w, a, b):
    """does the signed division overflow? never by a constant other than -1"""
    c = num(w, b)
    return cst('w32', 0) if c is not None and c % (1 << BITS[w]) != (1 << BITS[w]) - 1 else node(('ovf', w), 0, a, b)


def amount(w, b):
    """a shift amount without a mask that the shift does itself"""
    if b.h == ('bin', w, 'and') and num(w, b.kids[1]) == BITS[w] - 1 and ty(b.kids[0]) == WTY[w]:
        return b.kids[0]
    if w == 'w64' and b.h == ('cvt', 'extendI32U') and b.kids[0].h == ('bin', 'w32', 'and') and num('w32', b.kids[0].kids[1]) == 63 and \
            ty(b.kids[0].kids[0]) == 'i32':
        return node(('cvt', 'extendI32U'), 0, b.kids[0].kids[0])
    return b


def log2(n):
    return n.bit_length() - 1 if n > 0 and n & (n - 1) == 0 else None


def binop(w, op, a, b):
    if op == 'add':
        return add(w, a, b)
    if op == 'sub':
        return sub(w, a, b)
    if op in ('shl', 'shrS', 'shrU', 'rotl', 'rotr'):
        b = amount(w, b)
    x, y = num(w, a), num(w, b)
    if x is not None and y is not None:
        if op[:3] not in ('div', 'rem'):
            return cst(w, fold(w, op, x, y))
        if op in ('divU', 'remU') and 0 < y < 1 << BITS[w] and x < 1 << BITS[w]:
            return cst(w, x // y if op == 'divU' else x % y)
        if op in ('divS', 'remS') and 0 < y < 1 << (BITS[w] - 1) and x < 1 << (BITS[w] - 1):
            return cst(w, x // y if op == 'divS' else x % y)
        return node(('bin', w, op), 0, a, b)
    if op in ('and', 'or', 'xor', 'mul'):
        if x is not None or (y is None and cmp(a, b) == 2):
            a, b = b, a
        if op == 'and' and small(w, a, b):
            return guard(w, a)
        n = num(w, b)
        if n is not None:
            if op == 'mul':
                return scale(w, n, a)
            if op == 'and' and a.h[0] == 'ld' and a.h[1][-1] == 's' and a.h[1][:3] == WTY[w] and n == (1 << int(a.h[1][4:-1])) - 1:
                return node(('ld', a.h[1][:-1] + 'u'), a.n, *a.kids[:2])
            if op == 'and' and n & (n + 1) == 0 and is_sum(w, a):
                r = strip(w, n + 1, a)
                if r is not a:
                    return binop(w, 'and', r, b)
            if op == 'and':
                k = (1 << BITS[w]) - n
                if 1 < k < 1 << (BITS[w] - 1) and k & (k - 1) == 0:
                    return sub(w, a, binop(w, 'and', a, cst(w, k - 1)))
            if n == 0 and op in ('or', 'xor'):
                return guard(w, a)
            if op == 'or' and is_sum(w, a) and a.n and apart_bits(w, n, a):
                return add(w, a, b)
            if n == 0 and op == 'and':
                return cst(w, 0)
            if w == 'w32' and op == 'or' and n == 1 and is_bool(a):
                return b
            if w == 'w32' and op == 'xor' and n == 1 and is_bool(a):
                return Not(a)
            if w == 'w32' and op == 'and' and n == 1 and a.h == ('bin', 'w32', 'xor') and is_bool(a.kids[0]) and \
                    num('w32', a.kids[1]) == (1 << 32) - 1:
                return Not(a.kids[0])
        elif op == 'mul':
            if width(w, a) * width(w, b) <= 4 and width(w, a) + width(w, b) > 2:
                return mul(w, a, b)
    elif y == 0 and op in ('shl', 'shrS', 'shrU', 'rotl', 'rotr'):
        return guard(w, a)
    elif op == 'shl' and y is not None and y < BITS[w]:
        return scale(w, 1 << y, a)
    elif op == 'shrS' and a.h == ('sum', w) and y and a.n == 1 << y and num(w, a.kids[1]) == 0 and \
            signed_of(w, a.kids[0], BITS[w] - y):
        x = a.kids[0]
        return node(('ld', x.h[1][:-1] + 's'), x.n, *x.kids[:2])
    elif op in ('divU', 'remU') and y is not None and y < 1 << BITS[w] and log2(y) is not None:
        return binop(w, 'shrU', a, cst(w, log2(y))) if op == 'divU' else binop(w, 'and', a, cst(w, y - 1))
    elif op in ('remU', 'remS') and y is not None and 0 < y < 1 << (BITS[w] - 1):
        return sub(w, a, scale(w, y, binop(w, 'div' + op[-1], a, b)))
    elif w == 'w32' and op == 'shrU' and y == 31:
        return rel(w, 'ltS', a, cst(w, 0))
    return node(('bin', w, op), 0, a, b)


def apart_bits(w, n, t):
    """is the sum `t` a multiple of a power of two above `n`?"""
    z = 1 << BITS[w]
    while is_sum(w, t):
        z = min(z, t.n & -t.n)
        t = t.kids[1]
    c = num(w, t)
    return c is not None and c % z == 0 and n < z


WIDER = {'extendI32U': {'i32_8u': 'i64_8u', 'i32_16u': 'i64_16u', 'i32': 'i64_32u'},
         'extendI32S': {'i32_8s': 'i64_8s', 'i32_16s': 'i64_16s', 'i32': 'i64_32s', 'i32_8u': 'i64_8u', 'i32_16u': 'i64_16u'},
         'wrapI64': {'i64_8u': 'i32_8u', 'i64_16u': 'i32_16u', 'i64_8s': 'i32_8s', 'i64_16s': 'i32_16s', 'i64_32u': 'i32',
                     'i64_32s': 'i32'}}


def cvt(op, a):
    if op == 'wrapI64' and a.h[:2] == ('bin', 'w64') and a.h[2] in ('and', 'or', 'xor', 'mul'):
        return binop('w32', a.h[2], cvt(op, a.kids[0]), cvt(op, a.kids[1]))
    if a.h[0] == 'ld' and a.h[1] in WIDER.get(op, ()):
        return node(('ld', WIDER[op][a.h[1]]), a.n, *a.kids[:2])
    if op == 'wrapI64' and a.h in (('cvt', 'extendI32U'), ('cvt', 'extendI32S')) and ty(a.kids[0]) == 'i32':
        return a.kids[0]
    if op == 'wrapI64' and a.h == ('con', 'w64'):
        return cst('w32', a.n)
    if op == 'extendI32U' and a.h == ('con', 'w32'):
        return cst('w64', a.n % (1 << 32))
    if op == 'extendI32S' and a.h == ('cvt', 'wrapI64'):
        return unop('w64', 'ext32s', a.kids[0])
    if op == 'extendI32S' and a.h == ('bin', 'w32', 'shrS'):
        s, k = a.kids[0], num('w32', a.kids[1])
        if k in (16, 24) and s.h == ('sum', 'w32') and s.n == 1 << k and num('w32', s.kids[1]) == 0 and \
                s.kids[0].h == ('cvt', 'wrapI64'):
            return binop('w64', 'shrS', scale('w64', 1 << (32 + k), s.kids[0].kids[0]), cst('w64', 32 + k))
    return node(('cvt', op), 0, a)


def sel(c, a, b):
    n = num('w32', c)
    if n is not None:
        return b if n % (1 << 32) == 0 else a
    if a is b:
        return a
    x, y = num('w32', a), num('w32', b)
    if x == 1 and y == 0:
        return nz(c)
    if x == 0 and y == 1:
        return Not(c)
    c = nz(c)
    if c.h == ('not',):
        return node(('sel',), 0, c.kids[0], b, a)
    return node(('sel',), 0, c, a, b)


SSZ = {'i32': 4, 'i64': 8, 'f32': 4, 'f64': 8, 'i32_8': 1, 'i32_16': 2, 'i64_8': 1, 'i64_16': 2, 'i64_32': 4}


def lsz(op):
    return SSZ[op.rstrip('su')]


def place(a, off):
    """address and offset; a constant address takes the offset in"""
    c = num('w32', a)
    if c is not None and c + off < 1 << 32:
        return cst('w32', c + off), 0
    return a, off


def cut(op, v):
    """what a narrow store keeps of a value: drop a mask or a sign extension that it does not see"""
    if '_' not in op or ty(v) != op[:3]:
        return v
    w, k = 'w32' if op[:3] == 'i32' else 'w64', 8 * SSZ[op]
    if v.h == ('bin', w, 'and'):
        m = num(w, v.kids[1])
        if m is not None and m % (1 << k) == (1 << k) - 1 and ty(v.kids[0]) == op[:3]:
            return v.kids[0]
    if v.h == ('bin', w, 'shrS'):
        j, x = num(w, v.kids[1]), v.kids[0]
        if j == BITS[w] - k and x.h == ('sum', w) and x.n == 1 << j and num(w, x.kids[1]) == 0 and ty(x.kids[0]) == op[:3]:
            return x.kids[0]
    if v.h == ('ld', op + 's'):
        return node(('ld', op + 'u'), v.n, *v.kids[:2])
    return v


def store(op, off, m, a, v):
    a, off = place(a, off)
    v = cut(op, v)
    return node(('sto', op), off, m, a, v)


def unop(w, op, a):
    n = num(w, a)
    if n is None:
        if a.h[0] == 'ld' and op[:3] == 'ext' and a.h[1][:3] == WTY[w] and a.h[1][4:-1] == op[3:-1]:
            return node(('ld', a.h[1][:-1] + 's'), a.n, *a.kids[:2])
        if op[:3] == 'ext' and int(op[3:-1]) < BITS[w]:
            k = BITS[w] - int(op[3:-1])
            return binop(w, 'shrS', scale(w, 1 << k, a), cst(w, k))
        return node(('un', w, op), 0, a)
    b = BITS[w]
    n %= 1 << b
    if op == 'clz':
        r = b - n.bit_length()
    elif op == 'ctz':
        r = (n & -n).bit_length() - 1 if n else b
    elif op == 'popcnt':
        r = bin(n).count('1')
    else:
        k = int(op[3:-1])
        n %= 1 << k
        r = n - (1 << k) if n >> (k - 1) else n
    return cst(w, r)


def apart(a, o, n, b, p, m):
    """do the ranges a+o..+n and b+p..+m not meet, whatever the variables are?"""
    x, y = num('w32', a), num('w32', b)
    if x is not None and y is not None:
        return x < 1 << 32 and y < 1 << 32 and (x + o + n <= y + p or y + p + m <= x + o)
    if a is b:
        return o + n <= p or p + m <= o
    c = num('w32', sub('w32', a, b))
    if c is None:
        return False
    # a is b + c or b - d
    c %= 1 << 32
    d = (1 << 32) - c
    return (p + m <= c + o or c + o + n <= p) and (o + n <= d + p or d + p + m <= o)


def stored(op, sop, v):
    """what a load finds where `v` was just stored, if we can say it"""
    if op == sop and '_' not in op and ty(v) == op:
        return v
    if op == sop + 'u' and sop == 'i32_8' and ty(v) == 'i32':
        return binop('w32', 'and', v, cst('w32', 255))
    if op == 'i32' and sop == 'i64_32' and ty(v) == 'i64':
        return cvt('wrapI64', v)
    if op == 'i64_32u' and sop == 'i32' and ty(v) == 'i32':
        return cvt('extendI32U', v)
    if op == 'i64' and sop == 'f64' and ty(v) == 'f64':
        return cvt('i64ReinterpretF64', v)
    if op[:-1] == sop and op[-1] in 'su' and ty(v) == sop[:3]:
        w, n = 'w32' if sop[:3] == 'i32' else 'w64', 8 * lsz(op)
        return unop(w, 'ext%ds' % n, v) if op[-1] == 's' else binop(w, 'and', v, cst(w, (1 << n) - 1))
    if op == 'i64_32s' and sop == 'i32' and ty(v) == 'i32':
        return cvt('extendI32S', v)
    return None


def skip(op, off, a, m):
    """a load, past the stores that cannot meet it"""
    a, off = place(a, off)
    while m.h[0] == 'sto' and apart(a, off, lsz(op), m.kids[1], m.n, SSZ[m.h[1]]):
        m = m.kids[0]
    return node(('ld', op), off, m, a)


def load(op, off, a, m):
    """a load whose address is in range"""
    a, off = place(a, off)
    while m.h[0] == 'sto':
        if m.kids[1] is a and m.n == off:
            v = stored(op, m.h[1], m.kids[2])
            if v is not None:
                return v
            break
        if not apart(a, off, lsz(op), m.kids[1], m.n, SSZ[m.h[1]]):
            break
        m = m.kids[0]
    return node(('ld', op), off, m, a)


def base(m):
    while m.h[0] in ('sto', 'ov', 'os'):
        m = m.kids[0]
    return m


def inb(m, a, k):
    return node(('inb',), k, base(m), a)


def sep(m, a, off, sz):
    """not a value: a note that the second build made an access of `sz` bytes at `a + off`"""
    return node(('sep',), off, base(m), a, sz)


def inbn(m, a, n):
    return node(('inbn',), 0, base(m), a, n)


def msz(m):
    return node(('msz',), 0, base(m))


def grok(m, n):
    return node(('grok',), 0, base(m), n)


def mk(h, n, a, b, c):
    """rebuild a node with the simplifying constructors"""
    k = h[0]
    if k == 'sum':
        return add(h[1], scale(h[1], n, a), b)
    if k == 'bin':
        return binop(h[1], h[2], a, b)
    if k == 'rel':
        return rel(h[1], h[2], a, b)
    if k == 'not':
        return Not(a)
    if k == 'cvt':
        return cvt(h[1], a)
    if k == 'sel':
        return sel(a, b, c)
    if k == 'un':
        return unop(h[1], h[2], a)
    if k == 'sto':
        return store(h[1], n, a, b, c)
    if k == 'ld':
        return skip(h[1], n, b, a)
    if k == 'inb':
        return inb(a, b, n)
    if k == 'inbn':
        return inbn(a, b, c)
    if k == 'msz':
        return msz(a)
    if k == 'grok':
        return grok(a, b)
    if k == 'ovf':
        return ovf(h[1], a, b)
    if k == 'sep':
        return sep(a, b, n, c)
    return node(h, n, a, b, c)


VARS = ('var', 'vmem', 'vworld')
MEMS = ('vmem', 'sto', 'fill', 'copy', 'grow', 'rmem', 'asm', 'ov', 'os')


def inst(theta, t, memo):
    """replace variables, given by number"""
    r = memo.get(t)
    if r is None:
        if t.kids:
            r = mk(t.h, t.n, *(inst(theta, k, memo) for k in t.kids))
        elif t.h[0] in VARS and t.n in theta:
            u = theta[t.n]
            if t.h[0] == 'var' and ty(u) != t.h[1]:
                u = node(('as', t.h[1]), 0, u)
            if t.h[0] == 'vmem' and u.h[0] not in MEMS:
                u = node(('asm',), 0, u)
            r = u
        else:
            r = t
        memo[t] = r
    return r


def repl(x, y, t, memo):
    """put `y` for the term `x`"""
    if t is x:
        return y
    r = memo.get(t)
    if r is None:
        r = memo[t] = mk(t.h, t.n, *(repl(x, y, k, memo) for k in t.kids)) if t.kids else t
    return r


@lru_cache(maxsize=None)
def tops(x):
    """the subterms y & (2^(w-1) - 2^k), which are y - (y & (2^k - 1)) when y is not negative"""
    r = ()
    if x.h[0] == 'bin' and x.h[2] == 'and':
        w = x.h[1]
        n = num(w, x.kids[1])
        if n is not None:
            k = (1 << (BITS[w] - 1)) - n
            if 1 < k < 1 << 20 and k & (k - 1) == 0:
                r = (x,)
    for k in x.kids:
        r += tops(k)
    return tuple(dict.fromkeys(r))


@lru_cache(maxsize=None)
def choices(x):
    """the conditions of the selections inside `x`, inner ones first"""
    r = ()
    for k in x.kids:
        r += choices(k)
    return tuple(dict.fromkeys(r + ((x.kids[0],) if x.h == ('sel',) else ())))


@lru_cache(maxsize=None)
def truths(x):
    """the 0/1 terms inside `x`"""
    r = (x,) if x.kids and is_bool(x) else ()
    for k in x.kids:
        r += truths(k)
    return tuple(dict.fromkeys(r))


def show(t, d=0):
    if t.h[0] == 'con':
        return str(t.n)
    if not t.kids:
        return '%s%d' % (t.h[0][:2], t.n)
    if d > 7:
        return '..'
    if t.h[0] == 'sum':
        k = t.n if t.n < 1 << (BITS[t.h[1]] - 1) else t.n - (1 << BITS[t.h[1]])
        return '%s*%s + %s' % (k, show(t.kids[0], d + 1), show(t.kids[1], d + 1))
    return '%s%s(%s)' % ('.'.join(map(str, t.h)), t.n or '', ', '.join(show(k, d + 1) for k in t.kids if k.h != ('nil',)))
