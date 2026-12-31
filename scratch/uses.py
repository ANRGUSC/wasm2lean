"""uses.py ID...: proves cohort ids or own examples and lists the rules of the run for all lengths that the proof file uses (scratch/Uses.lean)."""
import glob, os, re, subprocess, sys
sys.path[:0] = ['bench', '.']
from wasm2lean import contract
from wasm2lean.check import run_lean, lean_exe, LIB, LEAN_DIR
import test_loops as tl, test_blocks as tb
out = os.environ.get('ADHOC_OUT', '/tmp/adhoc'); os.makedirs(out, exist_ok=True)
contract.build_prover()
sysroot = subprocess.run([lean_exe(), '--print-prefix'], cwd=LEAN_DIR, capture_output=True, text=True).stdout.strip()
res = []
for i in sys.argv[1:]:
    d = '/tmp/wu/' + i
    if re.fullmatch(r'D\d\d', i):
        w = next(p for p in glob.glob(os.environ['ADHOC_IMAGES'] + '/**/*', recursive=True) if re.search(i + r'(\.wasm|/image\.wasm)$', p))
        c = os.environ['CC2LEAN_COHORT'] + '/contracts/dev/' + i
        kit = contract.find_kit(c)
    elif i in tb.CASES:
        w, c, kit = tb.WASM, tb.write(d + '/c', i), tb.KIT
    else:
        w, c, kit = (tl.SCANS if i in tl.IN_SCANS else tl.WASM), tl.write(d + '/c', i), tl.KIT
    r = contract.prove(w, c, kit, d + '/out', timeout=300, verbose=True)
    res.append('%s label %s, %s s, all_lengths %s' % (i, r['label'], r.get('seconds'), r.get('all_lengths')))
    k = run_lean(['-M', '5500', '-s', '1000000', '--run', os.path.abspath('scratch/Uses.lean'), os.path.join(sysroot, 'lib', 'lean'), LIB, d + '/out'], LEAN_DIR, LIB, 200)
    lines = [l for l in k['out'].splitlines() if re.fullmatch(r'(theorems \d+|rule [A-Za-z0-9_.\']+ \d+)', l)]
    res += ['  ' + l for l in lines] or ['  no answer: ' + re.sub(r'[^A-Za-z .:]', '', k['out'][-300:])]
open(os.path.join(out, 'uses.txt'), 'w').write('\n'.join(res) + '\n')
print('\n'.join(l for l in res if not l.startswith('  rule')))
