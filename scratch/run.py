"""one case: tree, case folder, limit, tag. Prints label, seconds, memory; the steps go to a file."""
import sys, os, json, re
tree, d, limit, tag = sys.argv[1:]
sys.path.insert(0, tree); os.chdir(tree)
from wasm2lean import contract
contract.build_prover()
n = os.path.basename(d); log = '/tmp/%s-%s.log' % (tag, n)
if os.path.exists(log): os.remove(log)
os.environ['W2L_LOG'] = log
kit = tree + '/bench/contracts/example/CC2Lean.lean'
r = contract.prove(d + '/m.wasm', d, kit, '/tmp/w-%s-%s' % (tag, n), int(limit), True)
out = os.environ['ADHOC_OUT']
with open(out + '/0rows.txt', 'a') as f:
    f.write('%-5s %-9s %-14s %6s s %6.0f MB  %s | %s\n' % (tag, n, r['label'], r.get('seconds'), r.get('rss_mb') or 0, r.get('cause', '')[:90], len(r.get('premises') or [])))
if os.path.exists(log) and tag != 'base':
    keep = [l[:260] for l in open(log, errors='replace') if re.match(r'(\d+ )?(tt: |cut|note|bounds|kernel)', l)]
    open('%s/%s.txt' % (out, tag + '-' + n), 'w').writelines(keep[:150])
