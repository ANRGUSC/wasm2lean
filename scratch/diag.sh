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
r = contract.prove(w[0], c[0], kit[0], '/tmp/o', int(sys.argv[2]), True)
print("label", r['label'], "seconds", r.get('seconds'), flush=True)
pat = ['tables: the cases first \(few values: \w+\)', 'case \d+ needs the data segments', 'constant tables under conditions of the path: \d+ leaves', 'table index: at most \d+', 'block rule: \d+ bits', 'only steer: \w+', 'tables: ', 'trigger .*']
n = 0
for l in open('/tmp/o/lean.log'):
    if l.startswith('note'):
        for p in pat:
            m = re.search(p, l)
            if m and n < 40: print("step", m.group(0), flush=True); n += 1; break
P
