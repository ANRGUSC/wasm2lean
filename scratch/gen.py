"""Attack functions of reviewer review-wasm46: made-up data, fixed seed. Writes one folder per case below the folder given."""
import json, os, random, subprocess, sys
OUT = os.path.abspath(sys.argv[1])
R = random.Random(4646)

def runs(n, lo, hi, vals, first=None):
    s = sorted(R.sample(range(lo, hi), n))
    if first is not None: s[0] = first
    out, prev = [], None
    for a in s:
        v = R.choice([x for x in vals if x != prev]); out.append((a, v)); prev = v
    return out
def fold(rs, d, x):
    k = d
    for a, v in rs:
        if a <= x: k = v
    return k
def table(rs, d, n, f=lambda x: x): return [fold(rs, d, f(x)) for x in range(n)]
def lst(name, rs): return 'set_option maxRecDepth 20000 in\ndef %s : List (Nat × Nat) := [%s]\n' % (name, ',\n '.join(', '.join('(%d, %d)' % r for r in rs[i:i+12]) for i in range(0, len(rs), 12)))
def c_tab(t, ty='uint8_t'): return 'static const %s T[%d] = {%s};\n' % (ty, len(t), ','.join(map(str, t)))
CASES = {}
def case(n, expect, csrc, defs, res, kind='u32', region=0, sample=5):
    d = os.path.join(OUT, n); os.makedirs(d, exist_ok=True)
    sig = '[x], [out]' if region else '[x], []'
    pre = 'x.toNat < 2^32' + (' && out.length == %d' % region if region else '')
    text = f'''import CC2Lean
open CC2Lean
namespace {n}
{defs}def pre (i : In) : Bool := match i.scalars, i.regions with
  | {sig} => {pre}
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, o.regions with
  | {sig} => {res}
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[{sample}], {'[[' + ', '.join(['0'] * region) + ']]' if region else '[]'}⟩, by decide⟩
end {n}
'''
    open(d + '/Contract.lean', 'w').write(text)
    ps = [{'name': 'x', 'kind': kind}] + ([{'name': 'out', 'kind': 'region', 'mode': 'inout'}] if region else [])
    json.dump({'id': n, 'params': ps, 'returns': 'u32', 'result': 'x'}, open(d + '/contract.json', 'w'))
    c = '#include <stdint.h>\n' + csrc.replace('FN', 'cc2lean_' + n)
    open(d + '/m.c', 'w').write(c)
    subprocess.run(['clang', '-Os', '-fno-builtin', '--target=wasm32', '-ffreestanding', '-c', d + '/m.c', '-o', d + '/m.o'], check=True)
    subprocess.run(['wasm-ld', '--no-entry', '--gc-sections', '--strip-debug', '--export=__heap_base', '--export=cc2lean_' + n, d + '/m.o', '-o', d + '/m.wasm'], check=True)
    os.remove(d + '/m.o'); os.remove(d + '/m.c')
    CASES[n] = expect

LE = 'def at_ (y : Nat) : Nat := L.foldl (fun k r => if r.1 ≤ y then r.2 else k) %d\n'
GT = 'def at_ (y : Nat) : Nat := L.foldl (fun k r => if y < r.1 then k else r.2) %d\n'
U = 'uint32_t FN(uint32_t x) { return x < %du ? T[x] : %du; }\n'
u = lambda n, z, a='x.toNat': 'o.ret.toNat == if x.toNat < %d then at_ (%s) else %d' % (n, a, z)
V = range(1, 16)
# --- refused shapes and plain ones, all true
a = runs(300, 40, 16400, V); case('c_shift', 'true', c_tab(table(a, 6, 16384, lambda x: x + 37)) + U % (16384, 0), lst('L', a) + GT % 6, u(16384, 0, 'x.toNat + 37'))
a = runs(280, 5, 26000, V); case('c_late', 'true', c_tab(table(a, 2, 12000)) + U % (12000, 0), lst('L', a) + LE % 2, u(12000, 0))
a = runs(300, 5, 16000, V); b = list(a)
for i in (40, 141, 233): b[i], b[i + 1] = b[i + 1], b[i]
case('c_jumble', 'true', c_tab(table(b, 2, 16384)) + U % (16384, 0), lst('L', b) + GT % 2, u(16384, 0))
case('w_jumble', 'FALSE', c_tab(table(a, 2, 16384)) + U % (16384, 0), lst('L', b) + GT % 2, u(16384, 0))
a = runs(256, 5, 16000, V); case('c_256', 'true', c_tab(table(a, 2, 16384)) + U % (16384, 0), lst('L', a) + GT % 2, u(16384, 0))
case('c_255', 'true', c_tab(table(a[:-1], 2, 16384)) + U % (16384, 0), lst('L', a[:-1]) + GT % 2, u(16384, 0))
a = runs(300, 5, 16000, V, first=0); case('c_plain', 'true', c_tab(table(a, 2, 16384)) + U % (16384, 0), lst('L', a) + LE % 2, u(16384, 0))
b = a[:-1] + [(a[-1][0] + 1, a[-1][1])]
case('w_last', 'FALSE', c_tab(table(a, 2, 16384)) + U % (16384, 0), lst('L', b) + LE % 2, u(16384, 0))
b = a[:128] + [(a[128][0] - 1, a[128][1])] + a[129:]
case('w_128', 'FALSE', c_tab(table(a, 2, 16384)) + U % (16384, 0), lst('L', b) + LE % 2, u(16384, 0))
b = a[:200] + [(a[200][0], 3), (a[200][0], a[200][1])] + a[201:]
case('c_twice', 'true', c_tab(table(a, 2, 16384)) + U % (16384, 0), lst('L', b) + LE % 2, u(16384, 0))
a = runs(290, 5, 16000, V)
case('c_nest', 'true', c_tab(table(a, 2, 16384)) + U % (16384, 0), ''.join(lst('L%d' % i, a[58 * i:58 * i + 58]) for i in range(5)) +
     'def at_ (y : Nat) : Nat := [L0, L1, L2, L3, L4].foldl (fun k l => l.foldl (fun k r => if y < r.1 then k else r.2) k) 2\n', u(16384, 0))
a = [(128 * i, i) for i in range(256)]
case('c_nomem', 'true', 'uint32_t FN(uint32_t x) { return x < 32768u ? x >> 7 : 0u; }\n', lst('L', a) + LE % 0, u(32768, 0))
# --- signed argument behind functions of the contract
a = runs(290, 5, 19000, V); t = table(a, 2, 20000)
K = c_tab(t) + 'uint32_t FN(int32_t x) { return x < 0 ? 5u : x < 20000 ? T[x] : 21u; }\n'
H = 'def height (x : BitVec 64) : Int := (x.setWidth 32).toInt\n'
val = lambda c: 'def val (h : Int) : Nat := ' + c + '\n'
F = 'if h < 0 then 5 else if h < 20000 then at_ h.toNat else 21'
P = 'o.ret.toNat == val (height x)'
case('c_kite', 'true', K, H + lst('L', a) + GT % 2 + val(F), P, 'i32')
case('w_kunsig', 'FALSE', K, 'def height (x : BitVec 64) : Int := (x.toNat : Int)\n' + lst('L', a) + GT % 2 + val(F), P, 'i32')
case('w_kmin', 'FALSE', K, H + lst('L', a) + GT % 2 + val('if h ≤ -2147483648 then 4 else ' + F), P, 'i32')
case('w_kedge', 'FALSE', K, H + lst('L', a) + GT % 2 + val(F.replace('h < 20000', 'h ≤ 20000')), P, 'i32')
case('w_ktop', 'FALSE', K, lst('L', a) + GT % 2, 'o.ret.toNat == if 2147483648 < x.toNat then 5 else if x.toNat < 20000 then at_ x.toNat else 21', 'i32')
case('w_kneg', 'FALSE', K, H + 'def shown (h : Int) : Int := if h < -1 then -1 else h\n' + lst('L', a) + GT % 2 + val('if h < -1 then 5 else if h < 20000 then at_ h.toNat else 21'), P, 'i32')
# --- two tables, one wrong entry at the end of a page
pages, ix = [], []
for p in range(0, 20000, 32):
    q = tuple(t[p:p + 32])
    if q not in pages: pages.append(q)
    ix.append(pages.index(q))
def staged(pages): 
    f = [v for q in pages for v in q]
    return 'static const uint16_t S[%d] = {%s};\n' % (len(ix), ','.join(map(str, ix))) + c_tab(f) + 'uint32_t FN(uint32_t x) { return x < 20000u ? T[S[x >> 5] * 32u + (x & 31u)] : 21u; }\n'
case('c_page', 'true', staged(pages), lst('L', a) + GT % 2, u(20000, 21))
q = [list(p) for p in pages]; one = next(i for i in range(200, len(pages)) if ix.count(i) == 1); q[one][31] ^= 1
case('w_page', 'FALSE', staged(q), lst('L', a) + GT % 2, u(20000, 21))
# --- bytes from the number: the value 13 stands at one input only
a = [(s, v if v != 13 else 12) for s, v in a]; a = [r for i, r in enumerate(a) if i == 0 or r[1] != a[i - 1][1]]
j = next(i for i in range(150, len(a) - 1) if a[i + 1][0] - a[i][0] > 3); a = a[:j + 1] + [(a[j][0] + 1, 13), (a[j][0] + 2, a[j][1])] + a[j + 1:]
assert len(a) >= 256
B = c_tab(table(a, 2, 20000)) + 'uint32_t FN(int32_t x, uint8_t *o) { uint32_t c = x < 0 ? 5u : x < 20000 ? T[x] : 5u; o[0] = (uint8_t)(3u * c); o[1] = (uint8_t)(200u - c); return 7u * c; }\n'
G = H + lst('L', a) + GT % 2 + val('if 0 ≤ h ∧ h < 20000 then at_ h.toNat else 5')
case('c_kiln', 'true', B, G, 'let c := val (height x)\n    o.ret.toNat == 7 * c && out == [BitVec.ofNat 8 (3 * c), BitVec.ofNat 8 (200 - c)]', 'i32', 2)
case('w_kiln', 'FALSE', B, G, 'let c := val (height x)\n    o.ret.toNat == 7 * c && out == [BitVec.ofNat 8 (3 * c), BitVec.ofNat 8 (if c = 13 then 0 else 200 - c)]', 'i32', 2)
case('w_kilnu', 'FALSE', B, G.replace('5\n', '5\n').replace('(x.setWidth 32).toInt', '((x.setWidth 32).toNat : Int)').replace('else 5', 'else if h < 2147483648 then 5 else 6'), 'let c := val (height x)\n    o.ret.toNat == 7 * c && out == [BitVec.ofNat 8 (3 * c), BitVec.ofNat 8 (200 - c)]', 'i32', 2)

# --- the same refused shapes over 20 bits of input
def big(t):
    pg, ix = {}, []
    for p in range(0, len(t), 256): ix.append(pg.setdefault(tuple(t[p:p + 256]), len(pg)))
    return 'static const uint16_t S[%d] = {%s};\n' % (len(ix), ','.join(map(str, ix))) + c_tab([v for q in pg for v in q]) + 'uint32_t FN(uint32_t x) { return x < %du ? T[S[x >> 8] * 256u + (x & 255u)] : 21u; }\n' % len(t)
N = 1 << 20
a = runs(300, 40, N, V); case('c_big', 'true', big(table(a, 6, N, lambda x: x + 37)), lst('L', a) + GT % 6, u(N, 21, 'x.toNat + 37'))
b = list(a)
for i in (40, 141, 233): b[i], b[i + 1] = b[i + 1], b[i]
def fast(rs, d, n):
    t = [d] * n
    for p, v in rs: t[p:] = [v] * (n - p)
    return t
case('c_bigj', 'true', big(fast(b, 6, N)), lst('L', b) + GT % 6, u(N, 21))
case('c_bigp', 'true', big(fast(a, 6, N)), lst('L', a) + GT % 6, u(N, 21))

# --- signed conditions with two sides
a = runs(290, 5, 19000, [v for v in V if v != 5]); t = table(a, 2, 20000)
K = c_tab(t) + 'uint32_t FN(int32_t x) { return x < 0 ? 5u : x < 20000 ? T[x] : 21u; }\n'
S = lambda neg='-2147483648 ≤ h ∧ h < 0', mid='0 ≤ h ∧ h < 20000': 'if %s then 5 else if %s then at_ h.toNat else 21' % (neg, mid)
sg = lambda n, e, f, h=H: case(n, e, K, h + lst('L', a) + GT % 2 + val(f), P, 'i32')
sg('c_s', 'true', S())
sg('w_smin', 'FALSE', S(neg='-2147483647 ≤ h ∧ h < 0'))
sg('w_stop', 'FALSE', S(mid='0 ≤ h ∧ h ≤ 20000'))
sg('w_sneg', 'FALSE', S(neg='-2147483648 ≤ h ∧ h < -1', mid='-1 ≤ h ∧ h < 20000'))
sg('w_suns', 'FALSE', S(), 'def height (x : BitVec 64) : Int := (x.toNat : Int)\n')
json.dump(CASES, open(OUT + '/cases.json', 'w'), indent=0)
