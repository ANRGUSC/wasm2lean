#!/bin/bash
# Own controls, one after the other. Scratch, not for merging. Arguments: names
python3 - "$@" <<'P'
import json, os, sys
sys.path.insert(0, '.')
from wasm2lean import contract
contract.build_prover()
for n in sys.argv[1:]:
    d = os.path.abspath('scratch/cases/' + n); o = '/tmp/o-' + n
    r = contract.prove(d + '/x.wasm', d, os.path.abspath('bench/contracts/example/CC2Lean.lean'), o, 300, True)
    print("case", n, "label", r['label'], "seconds", r.get('seconds'), "mb", r.get('rss_mb'), flush=True)
    log = open(o + '/lean.log').read() if os.path.exists(o + '/lean.log') else ''
    open(os.environ['ADHOC_OUT'] + '/' + n + '.txt', 'w').write(json.dumps(r, indent=1) + '\n' + log[:30000])
P
