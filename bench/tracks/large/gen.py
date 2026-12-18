#!/usr/bin/env python3
"""Programs of the large-modules track.

  python3 bench/tracks/large/gen.py OUTDIR          # writes one C file per program

The programs are generated: every program is a C file with thousands of functions
drawn from fourteen templates (arithmetic chains in 32 and 64 bits, bounded loops,
dense switches, static buffers, state machines, direct and indirect calls, bit
tricks, nested loops with early exits, byte buffers supplied by the test harness,
mixed-width conversions, arrays of structs).  Generation is deterministic in the
seed, so the programs are fixed by this file; `bench/splits/large.json` records the
sha256 of every generated source next to its split.

Only integer code is generated (floating point has its own track).  Every loop is
bounded and every call chain has bounded depth, so each exported function returns
or traps quickly on any argument.
"""
import hashlib, os, random, sys

# (program, seed, number of functions); sizes are of the clang -O2 build
PROGRAMS = [
    ('large_064k_a', 101, 470), ('large_064k_b', 102, 470),
    ('large_128k_a', 201, 940), ('large_128k_b', 202, 940),
    ('large_256k_a', 301, 1880), ('large_256k_b', 302, 1880),
    ('large_512k_a', 401, 3760), ('large_512k_b', 402, 3760),
    ('large_1m_a', 501, 9300), ('large_1m_b', 502, 9300),
]

PRELUDE = '''typedef unsigned int u32;
typedef unsigned long long u64;
typedef unsigned short u16;
typedef unsigned char u8;
typedef u32 (*fn2)(u32, u32);
static inline u32 rotl32(u32 x, u32 k) { return (x << (k & 31)) | (x >> ((32 - k) & 31)); }
static inline u64 rotl64(u64 x, u32 k) { return (x << (k & 63)) | (x >> ((64 - k) & 63)); }
struct rec { u32 a; u16 b; u8 c; u8 d; };
'''

CONSTS = [0, 1, 2, 3, 5, 7, 8, 16, 31, 255, 256, 1000, 65535, 0x7fffffff, 0x80000000, 0xffffffff]


class Gen:
    def __init__(self, seed, nfuncs):
        self.r = random.Random(seed)
        self.n = nfuncs
        self.out = []
        self.exports = []
        self.callable = []      # (name, depth) of functions u32(u32,u32)
        self.unref = []         # callable functions that are neither exported nor called yet
        self.nbuf = 0

    # ----- expressions
    def const(self, w):
        r = self.r
        c = r.choice(CONSTS) if r.random() < 0.6 else r.getrandbits(32)
        if w == 64:
            if r.random() < 0.5:
                c |= r.getrandbits(32) << 32
            return '%dull' % c
        return '%du' % c

    def expr(self, vs, depth, w=32):
        r = self.r
        if depth <= 0 or r.random() < 0.18:
            return r.choice(vs) if r.random() < 0.7 else self.const(w)
        a = self.expr(vs, depth - 1, w)
        b = self.expr(vs, depth - 1, w)
        k = r.random()
        if k < 0.50:
            return '(%s %s %s)' % (a, r.choice(['+', '-', '*', '^', '&', '|']), b)
        if k < 0.64:
            return '(%s %s %d)' % (a, r.choice(['<<', '>>']), r.randrange(1, w - 1))
        if k < 0.72:
            return 'rotl%d(%s, %d)' % (w, a, r.randrange(1, w - 1))
        one = '1u' if w == 32 else '1ull'
        if k < 0.79:
            return '(%s / (%s | %s))' % (a, b, one)
        if k < 0.85:
            return '(%s %% (%s | %s))' % (a, b, one)
        if k < 0.90:
            ty = 'int' if w == 32 else 'long long'
            return '((%s)((%s)%s >> %d))' % ('u32' if w == 32 else 'u64', ty, a, r.randrange(1, w - 1))
        c = self.expr(vs, depth - 2, w)
        d = self.expr(vs, depth - 2, w)
        return '(%s %s %s ? %s : %s)' % (a, r.choice(['<', '>', '==', '!=', '<=']), b, c, d)

    def cond(self, vs):
        return '%s %s %s' % (self.expr(vs, 1), self.r.choice(['<', '>', '==', '!=', '<=', '>=']), self.expr(vs, 1))

    # ----- templates: each returns (signature kinds, C text of the body, depth, is fn2)
    def t_arith(self, name):
        r = self.r
        vs = ['a', 'b']
        body = []
        for i in range(r.randrange(2, 7)):
            body.append('  u32 t%d = %s;' % (i, self.expr(vs, r.randrange(2, 4))))
            vs.append('t%d' % i)
        body.append('  return %s;' % self.expr(vs, 2))
        return 'u32 %s(u32 a, u32 b)' % name, body, ['i32', 'i32'], 0, True

    def t_arith64(self, name):
        r = self.r
        vs = ['a', 'b']
        body = []
        for i in range(r.randrange(2, 6)):
            body.append('  u64 t%d = %s;' % (i, self.expr(vs, r.randrange(2, 4), 64)))
            vs.append('t%d' % i)
        body.append('  return %s;' % self.expr(vs, 2, 64))
        return 'u64 %s(u64 a, u64 b)' % name, body, ['i64', 'i64'], 0, False

    def t_loop(self, name):
        r = self.r
        body = ['  u32 acc = b, n = a & %d;' % r.choice([7, 15, 31]), '  for (u32 i = 0; i < n; i++) {']
        vs = ['acc', 'a', 'b', 'i']
        body.append('    acc = %s;' % self.expr(vs, 3))
        if r.random() < 0.7:
            body.append('    if (%s) acc ^= %s;' % (self.cond(vs), self.expr(vs, 2)))
            if r.random() < 0.4:
                body.append('    else acc += %s;' % self.expr(vs, 1))
        body += ['  }', '  return acc;']
        return 'u32 %s(u32 a, u32 b)' % name, body, ['i32', 'i32'], 0, True

    def t_switch(self, name):
        r = self.r
        k = r.randrange(5, 25)
        body = ['  switch (a %% %du) {' % k]
        vs = ['a', 'b']
        for i in range(k - 1):
            body.append('    case %d: return %s;' % (i, self.expr(vs, r.randrange(1, 3))))
        body += ['    default: return %s;' % self.expr(vs, 2), '  }']
        return 'u32 %s(u32 a, u32 b)' % name, body, ['i32', 'i32'], 0, True

    def t_mem(self, name):
        r = self.r
        self.nbuf += 1
        buf = 'buf%d' % self.nbuf
        self.out.append('static u32 %s[64];' % buf)
        vs = ['a', 'b']
        body = ['  %s[a & 63] = %s;' % (buf, self.expr(vs, 2)), '  u32 s = 0;',
                '  for (u32 j = 0; j < %d; j++) s += %s[(a + j * %d) & 63] ^ j;' % (r.randrange(3, 12), buf, r.choice([1, 3, 5, 7])),
                '  %s[b & 63] += s;' % buf, '  return s + %s[%d];' % (buf, r.randrange(64))]
        return 'u32 %s(u32 a, u32 b)' % name, body, ['i32', 'i32'], 0, True

    def t_state(self, name):
        r = self.r
        s = r.randrange(3, 8)
        body = ['  u32 st = a %% %du, acc = b, steps = (a >> 8) & 15;' % s, '  while (steps--) {', '    switch (st) {']
        vs = ['acc', 'a', 'b', 'st']
        for i in range(s):
            body.append('      case %d: acc = %s; st = %s %% %du; break;' % (i, self.expr(vs, 2), self.expr(vs, 1), s))
        body += ['      default: st = 0;', '    }', '  }', '  return acc ^ st;']
        return 'u32 %s(u32 a, u32 b)' % name, body, ['i32', 'i32'], 0, True

    def pick(self, maxdepth):
        """an earlier callable function, preferring ones nobody refers to yet"""
        r = self.r
        cands = [c for c in self.unref if c[1] <= maxdepth]
        if cands and r.random() < 0.8:
            c = r.choice(cands)
            self.unref.remove(c)
            return c
        cands = [c for c in self.callable[-400:] if c[1] <= maxdepth]
        return r.choice(cands) if cands else None

    def t_call(self, name):
        r = self.r
        fs = [self.pick(2) for _ in range(r.randrange(2, 5))]
        fs = [f for f in fs if f]
        if len(fs) < 2:
            return self.t_arith(name)
        vs = ['a', 'b']
        body = []
        for i, f in enumerate(fs):
            body.append('  u32 c%d = %s(%s, %s);' % (i, f[0], self.expr(vs, 1), self.expr(vs, 1)))
            vs.append('c%d' % i)
        body.append('  return %s;' % self.expr(vs, 2))
        return 'u32 %s(u32 a, u32 b)' % name, body, ['i32', 'i32'], max(f[1] for f in fs) + 1, True

    def t_indirect(self, name):
        r = self.r
        fs = [self.pick(2) for _ in range(4)]
        if any(f is None for f in fs):
            return self.t_arith(name)
        self.nbuf += 1
        tab = 'tab%d' % self.nbuf
        self.out.append('static const fn2 %s[4] = { %s };' % (tab, ', '.join(f[0] for f in fs)))
        body = ['  return %s[(a ^ b) & 3](%s, %s);' % (tab, self.expr(['a', 'b'], 1), self.expr(['a', 'b'], 1))]
        return 'u32 %s(u32 a, u32 b)' % name, body, ['i32', 'i32'], max(f[1] for f in fs) + 1, True

    def t_bits(self, name):
        r = self.r
        k = r.randrange(4)
        if k == 0:
            body = ['  u32 c = 0, x = a ^ b;', '  while (x) { c += x & 1; x >>= 1; }', '  return c * %s;' % self.const(32)]
        elif k == 1:
            body = ['  u32 x = a | 1u, n = 0;', '  while (!(x & 0x80000000u)) { x <<= 1; n++; }', '  return n + (b & %s);' % self.const(32)]
        elif k == 2:
            body = ['  u32 x = a, y = 0;', '  for (u32 i = 0; i < 32; i++) { y = (y << 1) | (x & 1); x >>= 1; }', '  return y ^ b;']
        else:
            body = ['  u32 x = a;', '  x ^= x >> %d; x *= %s; x ^= x >> %d; x *= %s; x ^= x >> %d;' % (
                r.randrange(11, 19), self.const(32), r.randrange(11, 19), self.const(32), r.randrange(11, 19)), '  return x + b;']
        return 'u32 %s(u32 a, u32 b)' % name, body, ['i32', 'i32'], 0, True

    def t_nested(self, name):
        vs = ['acc', 'i', 'j', 'a', 'b']
        body = ['  u32 acc = a, n = a & 7, m = b & 7;', '  for (u32 i = 0; i <= n; i++) {', '    for (u32 j = 0; j <= m; j++) {',
                '      if (%s) continue;' % self.cond(vs), '      acc = %s;' % self.expr(vs, 2),
                '      if (%s) break;' % self.cond(vs), '    }', '    if (acc == %s) return i;' % self.const(32), '  }', '  return acc;']
        return 'u32 %s(u32 a, u32 b)' % name, body, ['i32', 'i32'], 0, True

    def t_ladder(self, name):
        r = self.r
        vs = ['a', 'b', 'c']
        body = []
        for i in range(r.randrange(3, 8)):
            body.append('  %sif (%s) return %s;' % ('else ' if i else '', self.cond(vs), self.expr(vs, 2)))
        body.append('  return %s;' % self.expr(vs, 2))
        return 'u32 %s(u32 a, u32 b, u32 c)' % name, body, ['i32', 'i32', 'i32'], 0, False

    def t_bytes(self, name):
        r = self.r
        k = r.randrange(3)
        if k == 0:
            body = ['  u32 h = %s;' % self.const(32), '  for (u32 i = 0; i < n; i++) h = (h ^ p[i]) * %s;' % self.const(32), '  return h;']
        elif k == 1:
            body = ['  u32 s1 = 1, s2 = 0;', '  for (u32 i = 0; i < n; i++) { s1 = (s1 + p[i]) % 65521u; s2 = (s2 + s1) % 65521u; }', '  return (s2 << 16) | s1;']
        else:
            body = ['  u32 c = 0;', '  for (u32 i = 0; i + 1 < n; i++) if (p[i] %s p[i + 1]) c += p[i];' % r.choice(['<', '>', '==']), '  return c;']
        return 'u32 %s(const u8 *p, u32 n)' % name, body, ['ptr:48', 'u48'], 0, False

    def t_mixed(self, name):
        vs = ['a', '(u64)b', '((u64)b << 32)']
        body = ['  u64 t = %s;' % self.expr(vs, 3, 64), '  u32 lo = (u32)t, hi = (u32)(t >> 32);',
                '  return %s;' % self.expr(['lo', 'hi', 'b'], 2)]
        return 'u32 %s(u64 a, u32 b)' % name, body, ['i64', 'i32'], 0, False

    def t_struct(self, name):
        r = self.r
        self.nbuf += 1
        tab = 'recs%d' % self.nbuf
        self.out.append('static struct rec %s[16];' % tab)
        vs = ['a', 'b']
        body = ['  struct rec *p = &%s[a & 15], *q = &%s[b & 15];' % (tab, tab),
                '  p->a += %s;' % self.expr(vs, 2), '  p->b = (u16)(%s);' % self.expr(vs, 1), '  q->c ^= (u8)(%s);' % self.expr(vs, 1),
                '  q->d = (u8)(p->b >> %d);' % r.randrange(1, 9), '  return p->a + q->b + p->c * %du + q->d;' % r.randrange(2, 99)]
        return 'u32 %s(u32 a, u32 b)' % name, body, ['i32', 'i32'], 0, True

    TEMPLATES = [('t_arith', 12), ('t_arith64', 8), ('t_loop', 10), ('t_switch', 8), ('t_mem', 7), ('t_state', 7),
                 ('t_call', 12), ('t_indirect', 4), ('t_bits', 7), ('t_nested', 7), ('t_ladder', 6), ('t_bytes', 5),
                 ('t_mixed', 4), ('t_struct', 3)]

    def generate(self):
        r = self.r
        names = [t for t, w in self.TEMPLATES for _ in range(w)]
        for i in range(self.n):
            t = r.choice(names)
            name = 'f%04d_%s' % (i, t[2:])
            sig, body, kinds, depth, fn2 = getattr(self, t)(name)
            exported = (not fn2) or r.random() < 0.45 or i >= self.n - 8
            attr = '__attribute__((noinline)) ' if (fn2 and r.random() < 0.5) else ''
            self.out.append('%s%s {\n%s\n}' % (attr, sig, '\n'.join(body)))
            if exported:
                self.exports.append('// @export %s(%s)' % (name, ','.join(kinds)))
            if fn2:
                self.callable.append((name, depth))
                if not exported:
                    self.unref.append((name, depth))
        # every remaining unreferenced function is called from an exported dispatcher
        k = 0
        while self.unref:
            fs, self.unref = self.unref[:8], self.unref[8:]
            name = 'f%04d_dispatch' % (self.n + k)
            k += 1
            body = ['  switch (a & 7) {'] + ['    case %d: return %s(b, a >> 3);' % (i, f[0]) for i, f in enumerate(fs)] + \
                   ['    default: return b;', '  }']
            self.out.append('u32 %s(u32 a, u32 b) {\n%s\n}' % (name, '\n'.join(body)))
            self.exports.append('// @export %s(i32,i32)' % name)
        return '\n'.join(self.exports) + '\n' + PRELUDE + '\n'.join(self.out) + '\n'


def main():
    outdir = sys.argv[1]
    os.makedirs(outdir, exist_ok=True)
    only = set(sys.argv[2:])
    for prog, seed, n in PROGRAMS:
        if only and prog not in only:
            continue
        text = Gen(seed, n).generate()
        with open(os.path.join(outdir, prog + '.c'), 'w') as f:
            f.write(text)
        print('%s %d functions, %d bytes, sha256 %s' % (prog, n, len(text), hashlib.sha256(text.encode()).hexdigest()))


if __name__ == '__main__':
    main()
