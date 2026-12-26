"""Can the premises of a certificate with a stack frame hold at all?

The theorems of the classes S3 and S4 assume that only the listed instructions touch the frames, and that the stack
has room at every matched call. A premise that no run meets would make the theorem empty. This module runs both builds
on a few concrete inputs and looks for runs that finish and meet every premise. It is a test, not a proof: it can
only cost rows, and what it reports is a number of runs.
"""
import itertools
import math
import random
import struct
import time

M32, M64 = (1 << 32) - 1, (1 << 64) - 1
SIZE = {'i32': 4, 'i64': 8, 'f32': 4, 'f64': 8}
AREA, TOP = 4096, 1 << 20


class Trap(Exception):
    pass


class Halt(Exception):
    """out of steps, or an instruction that this machine does not know"""


def signed(x, n):
    return x - (1 << n) if x >> (n - 1) else x


def fl(b, w):
    return struct.unpack('<f' if w == 32 else '<d', b.to_bytes(w // 8, 'little'))[0]


def bits(x, w):
    try:
        return int.from_bytes(struct.pack('<f' if w == 32 else '<d', x), 'little')
    except OverflowError:
        return 0x7F800000 | (x < 0) << 31


def compare(op, a, b, n):
    if op[-1] == 'S':
        a, b = signed(a, n), signed(b, n)
    k = op[:2]
    return int(a == b if k == 'eq' else a != b if k == 'ne' else a < b if k == 'lt' else a > b if k == 'gt' else a <= b if k == 'le' else a >= b)


def binary(op, a, b, n):
    m = (1 << n) - 1
    if op[:3] in ('div', 'rem'):
        if b == 0:
            raise Trap
        if op[-1] == 'U':
            return a // b if op[0] == 'd' else a % b
        x, y = signed(a, n), signed(b, n)
        q = abs(x) // abs(y) * (1 if (x < 0) == (y < 0) else -1)
        if op[0] == 'd' and q >> (n - 1) == 1:
            raise Trap
        return (q if op[0] == 'd' else x - q * y) & m
    s = b % n
    return {'add': a + b, 'sub': a - b, 'mul': a * b, 'and': a & b, 'or': a | b, 'xor': a ^ b, 'shl': a << s, 'shrU': a >> s,
            'shrS': signed(a, n) >> s, 'rotl': a << s | a >> (n - s), 'rotr': a >> s | a << (n - s)}[op] & m


def unary(op, a, n):
    if op == 'clz':
        return n - a.bit_length()
    if op == 'ctz':
        return (a & -a).bit_length() - 1 if a else n
    if op == 'popcnt':
        return bin(a).count('1')
    k = int(op[3:-1])
    return signed(a & ((1 << k) - 1), k) & ((1 << n) - 1)


def floating(op, stk):
    """the operations on floats that need no care about the payload of a NaN"""
    if 0x5B <= op <= 0x66:
        w, k = (32, op - 0x5B) if op <= 0x60 else (64, op - 0x61)
        b, a = fl(stk.pop(), w), fl(stk.pop(), w)
        return int([a == b, a != b, a < b, a > b, a <= b, a >= b][k])
    if 0x8B <= op <= 0xA6:
        w, k = (32, op - 0x8B) if op <= 0x98 else (64, op - 0x99)
        s = 1 << (w - 1)
        b = stk.pop()
        if k < 2:
            return b & (s - 1) if k == 0 else b ^ s
        if k == 13:
            return stk.pop() & (s - 1) | b & s
        y = fl(b, w)
        if k < 7:
            if y != y or math.isinf(y):
                return b
            if k == 6:
                return bits(math.sqrt(y) if y >= 0 else math.nan, w)
            return bits(math.copysign([math.ceil, math.floor, math.trunc, round][k - 2](y), y), w)
        x = fl(stk.pop(), w)
        if k == 10:
            z = x / y if y else math.nan if x == 0 or x != x else math.copysign(math.inf, x) * math.copysign(1, y)
        elif k > 10:
            z = math.nan if x != x or y != y else min(x, y) if k == 11 else max(x, y)
        else:
            z = x + y if k == 7 else x - y if k == 8 else x * y
        return bits(z, w)
    if op == 0xB6:
        return bits(fl(stk.pop(), 64), 32)
    if op == 0xBB:
        return bits(fl(stk.pop(), 32), 64)
    if 0xB2 <= op <= 0xB5 or 0xB7 <= op <= 0xBA:
        k, w = (op - 0xB2, 32) if op <= 0xB5 else (op - 0xB7, 64)
        a = stk.pop()
        return bits(float(signed(a, 32 if k < 2 else 64) if k % 2 == 0 else a), w)
    if 0xA8 <= op <= 0xAB or 0xAE <= op <= 0xB1:
        k, n = (op - 0xA8, 32) if op <= 0xAB else (op - 0xAE, 64)
        x = fl(stk.pop(), 32 if k < 2 else 64)
        if x != x or math.isinf(x):
            raise Trap
        x = math.trunc(x)
        if not (-(1 << (n - 1)) <= x < 1 << (n - 1) if k % 2 == 0 else 0 <= x < 1 << n):
            raise Trap
        return x & ((1 << n) - 1)
    raise Halt


class Run:
    """one invocation; `near` holds the accesses below the stack pointer by instructions that are not in `own`"""

    def __init__(self, M, mem, gs, own, sp, steps):
        self.M, self.mem, self.gs, self.own, self.sp, self.left = M, mem, gs, own, sp, steps
        self.near, self.low, self.laps, self.depth = [], sp, 0, 0

    def touch(self, a, n, site=None):
        if a + n > len(self.mem):
            raise Trap
        if a < self.sp and n and site not in self.own:
            self.near.append((a, a + n))

    def call(self, f, stk):
        M = self.M
        if f < M.nimp or self.depth > 60:
            raise Halt
        p, r = M.ftype(f)
        _, ls, body = M.m.funcs[f - M.nimp]
        cut = len(stk) - len(p)
        loc = stk[cut:] + [0] * len(ls)
        del stk[cut:]
        self.laps += self.depth > 0
        self.depth += 1
        new = []
        self.code(body, new, loc)
        self.depth -= 1
        stk += new[len(new) - len(r):] if r else []

    def code(self, code, stk, ls):
        """run a list of instructions: None at its end, or the label to leave to (a large number: return)"""
        mem, gs = self.mem, self.gs
        for pc, i in enumerate(code):
            o = i[0]
            self.left -= 1
            if self.left < 0:
                raise Halt
            if o == 'local.get':
                stk.append(ls[i[1]])
            elif o in ('i32.const', 'i64.const', 'f32.const', 'f64.const'):
                stk.append(i[1])
            elif o == 'local.set':
                ls[i[1]] = stk.pop()
            elif o == 'local.tee':
                ls[i[1]] = stk[-1]
            elif o == 'ibinop':
                b = stk.pop()
                stk.append(binary(i[2], stk.pop(), b, 32 if i[1] == 'w32' else 64))
            elif o == 'irelop':
                b = stk.pop()
                stk.append(compare(i[2], stk.pop(), b, 32 if i[1] == 'w32' else 64))
            elif o == 'load':
                T, *k = i[1].split('_')
                n = int(k[0][:-1]) // 8 if k else SIZE[T]
                a = stk.pop() + i[3]
                self.touch(a, n, (i[3], len(code) - pc - 1))
                v = int.from_bytes(mem[a:a + n], 'little')
                stk.append(signed(v, 8 * n) & (M32 if T == 'i32' else M64) if k and k[0][-1] == 's' else v)
            elif o == 'store':
                T, *k = i[1].split('_')
                n = int(k[0]) // 8 if k else SIZE[T]
                v = stk.pop()
                a = stk.pop() + i[3]
                self.touch(a, n, (i[3], len(code) - pc - 1))
                mem[a:a + n] = (v & ((1 << 8 * n) - 1)).to_bytes(n, 'little')
            elif o in ('block', 'loop', 'if'):
                p, r = self.M.block(i[1])
                body = i[2] if o != 'if' or stk.pop() else i[3]
                base = len(stk) - p
                while True:
                    l = self.code(body, stk, ls)
                    if l is None:
                        break
                    if l:
                        return l - 1
                    k = p if o == 'loop' else r
                    del stk[base:len(stk) - k]
                    if o != 'loop':
                        break
                    self.laps += 1
            elif o == 'br':
                return i[1]
            elif o == 'br_if':
                if stk.pop():
                    return i[1]
            elif o == 'br_table':
                k = stk.pop()
                return i[1][k] if k < len(i[1]) else i[2]
            elif o == 'return':
                return 1 << 30
            elif o == 'call':
                self.low = min(self.low, gs[0]) if gs else 0
                self.call(i[1], stk)
            elif o == 'call_indirect':
                f = (self.M.table or {}).get(stk.pop())
                if f is None or self.M.ftype(f) != self.M.m.types[i[1]]:
                    raise Trap
                self.call(f, stk)
            elif o == 'global.get':
                stk.append(gs[i[1]])
            elif o == 'global.set':
                gs[i[1]] = stk.pop()
            elif o == 'ieqz':
                stk.append(int(stk.pop() == 0))
            elif o == 'iunop':
                stk.append(unary(i[2], stk.pop(), 32 if i[1] == 'w32' else 64))
            elif o == 'cvt':
                if i[1] == 'wrapI64':
                    stk.append(stk.pop() & M32)
                elif i[1] == 'extendI32S':
                    stk.append(signed(stk.pop(), 32) & M64)
            elif o == 'drop':
                stk.pop()
            elif o == 'select':
                c, b, a = stk.pop(), stk.pop(), stk.pop()
                stk.append(a if c else b)
            elif o == 'unreachable':
                raise Trap
            elif o == 'fnum':
                stk.append(floating(i[1], stk))
            elif o == 'memory.size':
                stk.append(len(mem) >> 16)
            elif o in ('memory.fill', 'memory.copy'):
                n, x, d = stk.pop(), stk.pop(), stk.pop()
                self.touch(d, n)
                if o == 'memory.copy':
                    self.touch(x, n)
                mem[d:d + n] = mem[x:x + n] if o == 'memory.copy' else bytes([x & 255]) * n
            elif o != 'nop':
                raise Halt
        return None


def inputs(ps, base):
    """arguments of the given types: pointers to different areas and small numbers"""
    wide = {'i32': [None, 5, 1, 0, 12], 'i64': [5, 1, 0, 12], 'f32': [0x3F800000, 0], 'f64': [0x3FF0 << 48, 0]}
    sets = [[base + AREA * (2 * i + 1) if v is None else v for v in wide[T]] for i, T in enumerate(ps)]
    n = math.prod(map(len, sets))
    if n <= 700:
        out = list(itertools.product(*sets))
        random.Random(8).shuffle(out)
        return out
    r = random.Random(8)
    return list(dict.fromkeys(tuple(r.choice(s[:3]) for s in sets) for _ in range(500)))


def memory(base, datas, kind):
    mem = bytearray(base + TOP)
    for d in datas:
        for mode, b in d:
            if mode[0] == 'active' and len(mode[-1]) == 1 and mode[-1][0][0] == 'i32.const':
                a = mode[-1][0][1]
                mem[a:a + len(b)] = b
    if kind:
        r = random.Random(kind)
        words = b''.join(struct.pack('<I', r.randrange(1, 9)) for _ in range(AREA // 4))
        text = bytes(r.randrange(97, 103) for _ in range(40)) + bytes(24)
        for k in range(24):
            mem[base + AREA * k:base + AREA * (k + 1)] = words if kind == 1 else text * (AREA // 64)
    return mem


def constant(init):
    return init[0][1] if len(init) == 1 and init[0][0].endswith('.const') else None


def meets(A, B, f, g, K, own, calls=False, rb=False, shared=True, seconds=1.0, steps=20000):
    """runs that finish, runs among them that meet the premises, and the most laps and calls in one of these

    `own` has the listed places of the first and the second build; None for a build without premise.
    `shared`: both builds start from the same globals, else each from its own initial ones."""
    ga, gb = ([constant(x) for *_, x in M.m.globals] for M in (A, B))
    ga = [65536 if v is None else v for v in ga]
    gb = list(ga) if shared else [65536 if v is None else v for v in gb]
    sp, end = ga[0], time.time() + seconds
    base = max([sp] + [m[-1][0][1] + len(b) for M in (A, B) for m, b in M.m.datas if m[0] == 'active' and constant(m[-1]) is not None])
    base = (base + 65536) & ~4095
    base += -base % 65536
    mems = [memory(base, [A.m.datas, B.m.datas], k) for k in (1, 2, 0)]
    done = met = laps = good = 0
    for args, mem in itertools.product(inputs(A.ftype(f)[0], base), mems):
        if time.time() > end or good >= 3:
            break
        runs = []
        for M, h, gs, o in ((A, f, ga, own[0]), (B, g, gb, own[1])):
            r = Run(M, bytearray(mem), list(gs), o or (), sp, steps)
            stk = list(args)
            try:
                r.call(h, stk)
                r.out = stk
            except Trap:
                r.out = 'trap'
            except (Halt, RecursionError):
                break
            runs.append((r, o))
        if len(runs) < 2:
            continue
        done += 1
        a, b = runs[0][0], runs[1][0]
        lo = min([sp] + ([a.low] if calls else []) + ([b.low] if calls and rb else [])) - K
        if lo >= 0 and all(y <= lo for r, o in runs if o is not None for _, y in r.near):
            met += 1
            n = min(a.laps, b.laps)
            laps = max(laps, n)
            good += n > 0 and a.out != 'trap'
    return done, met, laps
