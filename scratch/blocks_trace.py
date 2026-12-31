"""blocks_trace.py MODE NAME: one case of bench/test_blocks.py (a name of CASES or of WRONG) with the prover's notes and their times
(own examples only). MODE is default, only or never (W2L_LOOPS)."""
import os, re, sys
sys.path[:0] = ['bench', '.']
from wasm2lean import contract
import test_blocks as t
mode, name = sys.argv[1], sys.argv[2]
case, new = t.WRONG[name] if name in t.WRONG else (name, {})
out = os.environ.get('ADHOC_OUT', '/tmp/adhoc'); os.makedirs(out, exist_ok=True)
if mode != 'default': os.environ['W2L_LOOPS'] = mode
contract.build_prover()
d = '/tmp/wb/' + name
log = d + '.log'
os.environ['W2L_LOG'] = log
r = contract.prove(t.WASM, t.write(d + '/c', case, **new), t.KIT, d + '/out', timeout=int(os.environ.get('SECONDS_MAX', '200')), verbose=True)
print(name, r['label'], r.get('seconds'), 'seconds', r.get('rss_mb'), 'MB', str(r.get('cause'))[:300], flush=True)
lines, t0 = [], None
for l in open(log) if os.path.exists(log) else []:
    m = re.match(r'(\d{3,}) (note .*)', l)
    if not m:
        lines.append('    ' + l.rstrip()[:300]); continue
    t0 = t0 or int(m[1])
    lines.append('%.1f %s' % ((int(m[1]) - t0) / 1000, m[2][:600]))
open(os.path.join(out, name + '.txt'), 'w').write('\n'.join(lines[-1500:]) + '\n')
