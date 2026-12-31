#!/bin/bash
# reviewer's controls for pull request 45; not for merging
python3 - "$@" <<'P'
import os, sys, re, json
sys.path.insert(0, '.')
from wasm2lean import contract
contract.build_prover()
out = os.environ.get('ADHOC_OUT', '/tmp/out'); os.makedirs(out, exist_ok=True)
for n in sys.argv[1:]:
    d = os.path.abspath('scratch/cases/' + n)
    r = contract.prove(d + '/x.wasm', d, os.path.abspath('bench/contracts/example/CC2Lean.lean'), '/tmp/o-' + n, 300, True)
    log = open('/tmp/o-' + n + '/lean.log').read() if os.path.exists('/tmp/o-' + n + '/lean.log') else ''
    open(out + '/' + n + '.txt', 'w').write(json.dumps(r) + '\n' + log[:30000])
    print("case", n, r['label'], r.get('seconds'), r.get('rss_mb'), flush=True)
P
