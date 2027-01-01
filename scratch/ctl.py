# controls for the order of routes: the example functions with small bounds, in the normal order
import sys, os
sys.path.insert(0, 'bench'); sys.path.insert(0, '.')
import test_rounds as t
from wasm2lean import contract
contract.build_prover()
x = t.Rounds()
for a in sys.argv[1:]:
    i, n = a.split(':')
    r = x.run1(i, timeout=300, within=n)
    print('ctl', i, n, r['label'], r['seconds'], round(r['rss_mb'] or 0), 'rounds' if r['by_rounds'] else 'cases', flush=True)
