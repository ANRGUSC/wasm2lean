"""where.py MODE ID...: proves cohort ids or own examples (names of bench/test_loops.py or bench/test_blocks.py) and then lets the kernel
check each theorem of the proof file alone (scratch/Where.lean): which argument of which theorem it refuses.  Names and numbers only."""
import glob, os, re, subprocess, sys
sys.path[:0] = ['bench', '.']
from wasm2lean import contract
from wasm2lean.check import run_lean, lean_exe, LIB, LEAN_DIR
import test_loops as tl, test_blocks as tb
mode, ids = sys.argv[1], sys.argv[2:]
out = os.environ.get('ADHOC_OUT', '/tmp/adhoc'); os.makedirs(out, exist_ok=True)
if mode != 'default': os.environ['W2L_LOOPS'] = mode
contract.build_prover()
sysroot = subprocess.run([lean_exe(), '--print-prefix'], cwd=LEAN_DIR, capture_output=True, text=True).stdout.strip()
res = []
for i in ids:
    d = '/tmp/ww/' + i
    if re.fullmatch(r'D\d\d', i):
        w = next(p for p in glob.glob(os.environ['ADHOC_IMAGES'] + '/**/*', recursive=True) if re.search(i + r'(\.wasm|/image\.wasm)$', p))
        c = os.environ['CC2LEAN_COHORT'] + '/contracts/dev/' + i
        kit = contract.find_kit(c)
    elif i in tb.CASES or i in tb.WRONG:
        case, new = tb.WRONG[i] if i in tb.WRONG else (i, {})
        w, c, kit = tb.WASM, tb.write(d + '/c', case, **new), tb.KIT
    else:
        w, c, kit = (tl.SCANS if i in tl.IN_SCANS else tl.WASM), tl.write(d + '/c', i), tl.KIT
    r = contract.prove(w, c, kit, d + '/out', timeout=300, verbose=True)
    res.append('%s label %s, %s s, %s MB, check: %s' % (i, r['label'], r.get('seconds'), round(r.get('rss_mb') or 0), 'accepted' if r['label'] in contract.PROVED else re.sub(r'[^a-z ]', '', str(r.get('cause')).split(':')[0][:60])))
    if os.path.exists(d + '/out/Proof.olean'):
        k = run_lean(['-M', '5500', '-j', '2', '-s', '1000000', '--run', os.path.abspath('scratch/Where.lean'), os.path.join(sysroot, 'lib', 'lean'), LIB, d + '/out'], LEAN_DIR, LIB, 280)
        lines = [l for l in k['out'].splitlines() if l.startswith('theorem ')]
        res += ['  ' + l[:400] for l in lines] or ['  no answer of the kernel: ' + re.sub(r'[^A-Za-z .:]', '', k['out'][-200:])]
    else:
        res.append('  no proof file')
    print(res[-1] if len(res) else '', flush=True)
open(os.path.join(out, 'where.txt'), 'w').write('\n'.join(res) + '\n')
print('\n'.join(res))
