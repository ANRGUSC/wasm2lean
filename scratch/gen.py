#!/usr/bin/env python3
"""Reviewer's own functions for pull request 45 (not for merging). Writes cases/NAME/{x.wasm,contract.json,Contract.lean}."""
import json, os, subprocess, tempfile
H = os.path.dirname(os.path.abspath(__file__))
F = lambda i: i // 64 + i % 8                         # one table: 6000 bytes
FL = '({x} / 64 + {x} % 8)'
N = 6000
def arr(ty, n, xs, q='const'): return '__attribute__((used)) static %s %s %s[%d]={%s};\n' % (q, ty, n, len(xs), ','.join(map(str, xs)))
T = [F(i) for i in range(N)]
# two tables, a piece number times a stride: g(x) = (x % 32) / 4 + (x / 32) % 16
P = [(3 * k) % 16 for k in range(256)]                 # piece number of the group k
Q = [(l // 4 + ((p * 11) % 16)) if l < 32 else 77 for p in range(16) for l in range(40)]     # 11 is the inverse of 3 mod 16
two = arr('unsigned char', 'piece', P) + arr('unsigned char', 'leaf', Q)
Pbad = list(P); Pbad[201] = 200                       # stage two is read far past its table
twob = arr('unsigned char', 'piece', Pbad) + arr('unsigned char', 'leaf', Q)
badT = list(T); badT[4321] ^= 1
one = lambda t, q='const': arr('unsigned char', 't', t, q)
fn = lambda b: '__attribute__((export_name("cc2lean_K"))) unsigned K(unsigned x){%s}\n' % b
small = lambda n: arr('unsigned char', 't', [(i * i // 7) % 251 for i in range(n)])
rd = '(*(volatile const unsigned char*)&t[x])'
E1 = 'if x < 6000 then %s else 9' % FL.format(x='x')
E2 = 'if x < 8192 then (x %% 32) / 4 + (x / 32) %% 16 else %s' % '20'
GO = 'return x<6000?t[x]:9;'
G2 = 'return x<8192?leaf[piece[x>>5]*40+(x&31)]:20;'
ANY = 'x < 4294967296'
eq = lambda e: 'o.ret.toNat == (%s)' % e
TL = [(i*i//7)%251 for i in range(20)]
TV = '[%s].getD x 0' % ','.join(map(str,TL))
TWO = arr('unsigned char','t',TL) + arr('unsigned char','u',[v^1 for v in TL],'')
PUT = '__attribute__((export_name("put"))) void put(unsigned a,unsigned char v){u[a%20]=v;}\n'
C = {
 # correct controls
 'ok_one':    (one(T) + fn(GO), ANY, eq(E1)),
 'ok_two':    (two + fn(G2), ANY, eq(E2)),
 'ok_export': (one(T, 'volatile').replace('volatile', '') + fn(GO) + '__attribute__((export_name("put"))) void put(unsigned a,unsigned char v){t[a%6000]=v;}\n', ANY, eq(E1)),
 # must be refused
 'bad_entry': (one(badT) + fn(GO), ANY, eq(E1)),
 'bad_contract_one_value': (one(T) + fn(GO), ANY, eq('if x == 4321 then 0 else ' + E1)),
 'bad_range': (one(T) + fn(GO), ANY, eq(E1.replace('6000', '5999'))),
 'bad_outside': (one(T) + fn(GO), ANY, eq(E1.replace('else 9', 'else if x == 4294967295 then 8 else 9'))),
 'past_wrong': (one(T) + fn('return x<=6000?t[x]:9;'), ANY, eq(E1)),                        # wrong only at 6000, where the index passes the table
 'past_silent': (one(T) + fn('return x<=6000?t[x]:9;'), ANY, 'x == 6000 || ' + eq(E1)),     # true, silent at 6000: read of memory outside the segments
 'past_far': (one(T) + fn('return x<=6000?t[x*(x==6000?100000:1)]:9;'), ANY, 'x == 6000 || ' + eq(E1)),
 'stage_past': (twob + fn(G2), ANY, eq(E2)),
 'store_const': (one(T, '') + fn('t[4321]=0;' + GO), ANY, eq(E1)),
 'store_index': (one(T, '') + fn('t[(x%6000)&~1u]=0;' + GO), ANY, eq(E1)),
 # labels: the value that is read does not matter; compare with the base
 'lab_drop_2100': (small(2100) + fn('(void)%s; return x+5;' % rd), 'x < 2100', eq('x + 5')),
 'lab_drop_2600': (small(2600) + fn('(void)%s; return x+5;' % rd), 'x < 2600', eq('x + 5')),
 'lab_drop_1900': (small(1900) + fn('(void)%s; return x+5;' % rd), 'x < 1900', eq('x + 5')),
 'lab_drop_any':  (small(4000) + fn('if(x<4000)(void)%s; return x&7;' % rd), ANY, eq('x % 8')),
 'lab_bound':     (small(2100) + fn('return %s&3;' % rd), 'x < 2100', 'Nat.ble o.ret.toNat 3'),
 'dn_small': (small(10) + fn('if(x<10)(void)%s; return x&7;' % rd), ANY, eq('x % 8')),
 'dn_steer': (small(10) + fn('if(x<10){if(%s>9){asm volatile("");return x&7;} return x&7;} return x&7;' % rd), ANY, eq('x % 8')),
 'dn_ranges': (small(6000) + fn('(void)%s; return x+5;' % rd), 'x < 10 || (100 <= x && x < 110)', eq('x + 5')),
 'dn_large': (small(6000) + fn('if(x<16)(void)%s; return x&7;' % rd.replace('&t[x]','&t[x*300]')), ANY, eq('x % 8')),
 'dn_rel': (small(6000) + '__attribute__((export_name("cc2lean_K"))) unsigned K(unsigned x,unsigned n){(void)%s; return n-x;}\n' % rd, 'n <= 20 && x < n', eq('n - x')),
 'dn_value': (small(10) + fn('return x<10?t[x]:x&7;'), ANY, eq('if x < 10 then [%s].getD x 0 else x %% 8' % ','.join(str((i*i//7)%251) for i in range(10)))),
 'tr_block':  (one(T) + fn('if(x>=6000)return 9; unsigned v=%s; return (((x+64)>>3)&255)==200?v:5;' % rd), ANY, eq('if x < 6000 then (if ((x + 64) / 8) %% 256 == 200 then %s else 5) else 9' % FL.format(x='x'))),
 'tr_block_bad': (one(T) + fn('if(x>=6000)return 9; unsigned v=%s; return (((x+64)>>3)&255)==200?v:5;' % rd), ANY, eq('if x < 6000 then (if ((x + 64) / 8) % 256 == 200 then 5 else 5) else 9')),
 'tr_excluded': (small(6000) + fn('unsigned v=%s; if(x==3000)return v; return x&7;' % rd), 'x < 10 || (5000 <= x && x < 5010)', eq('x % 8')),
 'tr_masked': (small(6000) + fn('unsigned v=%s; return (x&7)+(v&(x>>13));' % rd), 'x < 10 || (5000 <= x && x < 5010)', eq('x % 8')),
 'tr_bit':  (one(T[:4608]) + fn('if(x>=4608)return 9; unsigned v=%s; return x&1024?v:5;' % rd), ANY, eq('if x < 4608 then (if x / 1024 %% 2 == 1 then %s else 5) else 9' % FL.format(x='x'))),
 'tr_bit_bad': (one(T[:4608]) + fn('if(x>=4608)return 9; unsigned v=%s; return x&1024?v:5;' % rd), ANY, eq('if x < 4608 then (if x / 1024 %% 2 == 1 then (if x == 1500 then 0 else %s) else 5) else 9' % FL.format(x='x'))),
 'tr_bit_any': (one(T[:4608]) + fn('if(x>=4608)return 9; unsigned v=%s; return x&1024?v:5;' % rd), ANY, 'true'),
 'lab_steer':     (small(2100) + fn('if(%s>9){asm volatile("");return x+5;} return x+5;' % rd), 'x < 2100', eq('x + 5')),
 # pull request 47: segment lengths around 1,024 bytes, and two segments in one module
 'sg_1024': (one(T[:1024]) + fn('return x<1024?t[x]:9;'), ANY, eq(E1.replace('6000','1024'))),
 'sg_1025': (one(T[:1025]) + fn('return x<1025?t[x]:9;'), ANY, eq(E1.replace('6000','1025'))),
 'sg_1025_bad': (one(T[:1024]+[T[1024]^1]) + fn('return x<1025?t[x]:9;'), ANY, eq(E1.replace('6000','1025'))),
 'sg_1024_bad': (one(T[:1023]+[T[1023]^1]) + fn('return x<1024?t[x]:9;'), ANY, eq(E1.replace('6000','1024'))),
 # two segments of the same length, a constant one and a writable one: the contract names the values of the first; the wrong one reads the second
 'sg_two': (TWO + fn('return x<20?t[x]:9;') + PUT, ANY, eq('if x < 20 then %s else 9' % TV)),
 'sg_two_bad': (TWO + fn('return x<20?u[x]:9;') + PUT, ANY, eq('if x < 20 then %s else 9' % TV)),
 # the table value can never reach the result, but the search does not know it (no square is 5 modulo 8)
 'sq_2100': (small(2100) + fn('unsigned v=%s; if(((x*x)&7)==5)return v; return x+5;' % rd), 'x < 2100', eq('x + 5')),
 'sq_2600': (small(2600) + fn('unsigned v=%s; if(((x*x)&7)==5)return v; return x+5;' % rd), 'x < 2600', eq('x + 5')),
 'sq_mask': (small(2100) + fn('unsigned v=%s; return (x&7)+(v&(x>>13));' % rd), 'x < 2100', eq('x % 8')),
 'sq_bad': (small(2100) + fn('unsigned v=%s; if(((x*x)&7)==5)return v; return x+5;' % rd), 'x < 2100', eq('if x == 1777 then 0 else x + 5')),
}
K = '''import CC2Lean
open CC2Lean
namespace K
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [a], [] => let x := a.toNat; decide (%s)
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, o.regions with
  | [a], [] => let x := a.toNat; %s
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[7], []⟩, by decide⟩
end K
'''
for n, (src, pre, post) in C.items():
    if not n.startswith(('sg_','sq_')): continue
    d = os.path.join(H, 'cases', n); os.makedirs(d, exist_ok=True)
    c = os.path.join(d, 'x.c'); open(c, 'w').write(src)
    subprocess.check_call(['clang', '-Os', '-fno-builtin', '--target=wasm32', '-c', c, '-o', '/tmp/x.o'])
    subprocess.check_call(['wasm-ld', '--no-entry', '--gc-sections', '--strip-debug', '--export=__heap_base', '/tmp/x.o', '-o', os.path.join(d, 'x.wasm')])
    open(os.path.join(d, 'Contract.lean'), 'w').write((K if n != 'dn_rel' else K.replace('[a], []','[a, b], []').replace('let x := a.toNat;','let x := a.toNat; let n := b.toNat;').replace('⟨[7], []⟩','⟨[7, 9], []⟩')) % (pre, post))
    json.dump({'id': 'K', 'params': [{'name': 'x', 'kind': 'u32'}] + ([{'name': 'n', 'kind': 'u32'}] if n == 'dn_rel' else []), 'returns': 'u32', 'result': 'review control'}, open(os.path.join(d, 'contract.json'), 'w'))
