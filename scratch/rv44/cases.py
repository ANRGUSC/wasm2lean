import json, os, sys, tempfile, shutil, subprocess, re
sys.path[:0] = ['bench', '.']
from wasm2lean import contract
import test_loops as t
H = 'scratch/rv44/'
out = os.environ['ADHOC_OUT']
contract.build_prover()

def leb(b, p):
    r = s = 0
    while True:
        x = b[p]; p += 1; r |= (x & 127) << s; s += 7
        if x < 128: return r, p
def table(data, f):
    """rewrite the function indices of the (single, active) element segment"""
    b = bytearray(data); p = 8
    while p < len(b):
        i = b[p]; n, q = leb(b, p + 1)
        if i == 9:
            c, r = leb(b, q); assert c == 1 and b[r] == 0 and b[r+1] == 0x41
            _, r = leb(b, r + 2); assert b[r] == 0x0B
            k, r = leb(b, r + 1); idx = list(b[r:r+k]); assert all(x < 128 for x in idx)
            new = f(idx); b[r:r+k] = bytes(new); print('table', idx, '->', new, flush=True); return bytes(b)
        p = q + n
    raise SystemExit('no table')
own = open(H + 'own.wasm', 'rb').read()
open('/tmp/swap.wasm', 'wb').write(table(own, lambda x: x[::-1]))
open('/tmp/same.wasm', 'wb').write(table(own, lambda x: [x[0]] * len(x)))
W = {'own': H + 'own.wasm', 'open': H + 'open.wasm', 'swap': '/tmp/swap.wasm', 'same': '/tmp/same.wasm'}
RT = ([('kind', 'u8'), ('n', 'u32')], ['p', 'q'], 'p.length == n.toNat && q.length == n.toNat && n.toNat ≤ 9000')
RW = ('⟨[1, 1], [[5], [6]]⟩',)
R1 = "p' == p && q' == if kind == 0 then p else p.map (· + 100)"
R2 = "p' == p && q' == if kind == 0 then p.map (· + 100) else p"
C = [  # name, module, id, case, returns, may be proved (Y yes, N never, ? either)
 ('route', 'own', 'Route', RT + (R1,) + RW, 'void', 'Y'),
 ('route-swapped-table', 'swap', 'Route', RT + (R1,) + RW, 'void', 'N'),
 ('route-swapped-table-and-contract', 'swap', 'Route', RT + (R2,) + RW, 'void', 'Y'),
 ('route-one-entry-replaced', 'same', 'Route', RT + (R1,) + RW, 'void', 'N'),
 ('route-exported-table', 'open', 'Route', RT + (R1,) + RW, 'void', 'C'),
 ('chase-wrong', 'own', 'Chase', ([], ['p'], 'p.idxOf 7 < p.length', "o.ret.toNat == p.idxOf 7", '⟨[], [[5, 7]]⟩'), 'u32', 'N'),
 ('second-wrong', 'own', 'Second', ([], ['p'], 'p.idxOf 7 + 1 < p.length && (p.drop (p.idxOf 7 + 1)).idxOf 7 + p.idxOf 7 + 1 < p.length', "p' == p && o.ret.toNat == p.idxOf 7", '⟨[], [[5, 7, 7]]⟩'), 'u32', 'N'),
 ('second-no-second-mark', 'own', 'Second', ([], ['p'], 'p.idxOf 7 < p.length', "p' == p", '⟨[], [[5, 7]]⟩'), 'u32', 'N'),
 ('badge-old-text', 'own', 'Badge', ([('n', 'u32')], ['p'], 'p.length == n.toNat && 6 ≤ n.toNat && n.toNat ≤ 9000', "p' == [0x48, 0x61, 0x72, 0x62, 0x6F, 0x72] ++ List.replicate (n.toNat - 6) 0x3D", '⟨[6], [[0, 0, 0, 0, 0, 0]]⟩'), 'void', 'N'),
 ('badge-new-text', 'own', 'Badge', ([('n', 'u32')], ['p'], 'p.length == n.toNat && 6 ≤ n.toNat && n.toNat ≤ 9000', "p' == [0x68, 0x61, 0x72, 0x62, 0x6F, 0x72] ++ List.replicate (n.toNat - 6) 0x3D", '⟨[6], [[0, 0, 0, 0, 0, 0]]⟩'), 'void', 'S'),
 ('round-wrong', 'own', 'Round', ([('n', 'u32')], ['p'], 'p.length == n.toNat && n.toNat ≤ 9000', "p' == List.replicate n.toNat 0x11 && o.ret.toNat == n.toNat + 7", '⟨[1], [[0]]⟩'), 'u32', 'N'),
 ('round', 'own', 'Round', ([('n', 'u32')], ['p'], 'p.length == n.toNat && n.toNat ≤ 9000', "p' == List.replicate n.toNat 0x11 && o.ret.toNat == (n.toNat + 7) / 8 * 8", '⟨[1], [[0]]⟩'), 'u32', 'Y'),
]
def prove(name, mod, i, case, ret, d, timeout):
    t.CASES[i] = case; t.RETURNS[i] = ret
    r = contract.prove(W[mod], t.write(d + '/c', i), t.KIT, d + '/out', timeout=timeout, verbose=True)
    log = d + '/out/lean.log'
    return r, open(log).read() if os.path.exists(log) else ''
if sys.argv[1] == 'cases':
    rows, bad = [], 0
    for mode in ('only', 'default'):
        if mode == 'only': os.environ['W2L_LOOPS'] = 'only'
        else: os.environ.pop('W2L_LOOPS', None)
        for name, mod, i, case, ret, want in C:
            d = tempfile.mkdtemp()
            r, log = prove(name, mod, i, case, ret, d, 100)
            ok = {'Y': r['label'] == 'unconditional', 'S': r['label'] == 'start-data', 'N': r['label'] == 'inconclusive' and 'compile' not in r['cause'], 'C': r['label'] in ('inconclusive', 'conditional')}[want]
            bad += not ok
            print('row', mode, name, 'want', want, 'label', r['label'], 'ok' if ok else 'UNEXPECTED', r.get('seconds'), r.get('rss_mb'), flush=True)
            rows.append(dict(mode=mode, name=name, want=want, label=r['label'], ok=ok, cause=r['cause'][:300], premises=r.get('premises'), seconds=r.get('seconds'), mb=r.get('rss_mb'), all_lengths=r.get('all_lengths'), notes=[l[:300] for l in log.splitlines() if 'no proof with loops' in l or 'no summary' in l][:4]))
            json.dump(rows, open(out + '/cases.txt', 'w'), indent=1, ensure_ascii=False)
    print('unexpected', bad)
else:   # plant faults in finished proofs
    sel = [('route', 'own') + C[0][2:5]]
    img = next(p for p, _, fs in os.walk(os.environ['ADHOC_IMAGES']) for f in fs if re.search(r'D22(\.wasm|/image\.wasm)$', os.path.join(p, f)))
    res = []
    env = dict(os.environ, LEAN_PATH=contract.LIB)
    for which in ('own', 'D22'):
        d = tempfile.mkdtemp()
        if which == 'own':
            wasm, i = W['own'], 'Route'
            r, _ = prove('route', 'own', i, C[0][3], 'void', d, 200); cdir = d + '/c'
        else:
            import glob
            wasm = next(p for p in glob.glob(os.environ['ADHOC_IMAGES'] + '/**/*', recursive=True) if re.search(r'D22(\.wasm|/image\.wasm)$', p))
            cdir = os.environ['CC2LEAN_COHORT'] + '/contracts/dev/D22'; i = 'D22'
            r = contract.prove(wasm, cdir, contract.find_kit(cdir), d + '/out', timeout=300)
        print('fault', which, 'before', r['label'], flush=True)
        good = d + '/good.olean'; shutil.copy(d + '/out/Proof.olean', good)
        for kind in ('none', 'drop', 'rename', 'type', 'value', 'sorry', 'axiom'):
            os.remove(d + '/out/Proof.olean')
            p = subprocess.run(['lean', '--run', H + 'Plant.lean', contract.LIB + ':' + d + '/out', good, d + '/out/Proof.olean', kind, i], capture_output=True, text=True, env=env, cwd=os.getcwd())
            if p.returncode:
                print('fault', which, kind, 'not planted'); res.append([which, kind, 'NOT PLANTED', (p.stdout + p.stderr)[-1500:] if which == 'own' else '']); continue
            v, _ = contract.judge(wasm, cdir, d + '/out')
            ok = ('label' in v) == (kind == 'none')
            res.append([which, kind, p.stdout.strip()[:200], v if which == 'own' else (v.get('label') or 'refused: ' + v['refused'][:120])])
            print('fault', which, kind, 'accepted' if 'label' in v else 'refused', 'ok' if ok else 'UNEXPECTED', flush=True)
        json.dump(res, open(out + '/faults.txt', 'w'), indent=1, ensure_ascii=False)
