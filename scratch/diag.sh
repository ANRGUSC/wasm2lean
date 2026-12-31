#!/bin/bash
# diagnosis: which way the prover takes; prints only fixed words and numbers
python3 - "$@" <<'P'
import os, re, sys, glob, json
sys.path.insert(0, '.')
from wasm2lean import contract
contract.build_prover()
print("images", os.environ.get('ADHOC_IMAGES'), flush=True)
root = os.environ['CC2LEAN_COHORT']; img = os.environ['ADHOC_IMAGES']
i = sys.argv[1]
w = [p for p in glob.glob(img + '/**/' + i + '*', recursive=True) if p.endswith('.wasm')]
c = [os.path.dirname(p) for p in glob.glob(root + '/**/' + i + '/contract.json', recursive=True)]
kit = glob.glob(root + '/**/CC2Lean.lean', recursive=True)
print("found", len(w), len(c), len(kit), flush=True)
os.environ['W2L_LOG'] = '/tmp/l'
r = contract.prove(w[0], c[0], kit[0], '/tmp/o', int(sys.argv[2]), True)
print("label", r['label'], "seconds", r.get('seconds'), flush=True)
pat = ['tables: the cases first \(few values: \w+\)', 'case \d+ needs the data segments', 'constant tables under conditions of the path: \d+ leaves', 'table index: at most \d+', 'block rule: \d+ bits', 'only steer: \w+', 'tables: ', '^\d+ note split', 'note no proof with loops', 'all lengths at once', 'trigger .*']
n = 0
F = open(os.environ['ADHOC_OUT'] + '/steps.txt', 'w')
print(json.dumps({k: r.get(k) for k in ('label', 'seconds', 'rss_mb')}), file=F)
for l in open('/tmp/l'):
    if ' note ' in l:
        for p in pat:
            m = re.search(p, l)
            if m and n < 80: print("step", l.split()[0][-7:], m.group(0), file=F); n += 1; break
P
