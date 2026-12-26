#!/usr/bin/env python3
"""Search counterexamples for a cohort: python3 bench/contracts/search.py COHORT_DIR WASM_DIR OUT_DIR [-t 300] [--json rows.json] [ID ...]"""
import argparse, json, os, sys
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..'))
from wasm2lean import counterexample

ap = argparse.ArgumentParser()
ap.add_argument('cohort'); ap.add_argument('wasm'); ap.add_argument('out'); ap.add_argument('ids', nargs='*')
ap.add_argument('-t', type=int, default=300); ap.add_argument('-n', type=int, default=20000); ap.add_argument('--json')
a = ap.parse_args()
rows = []
for i in a.ids or sorted(os.listdir(os.path.join(a.cohort, 'contracts', 'dev'))):
    r = counterexample.find(os.path.abspath(os.path.join(a.wasm, i + '.wasm')), os.path.abspath(os.path.join(a.cohort, 'contracts', 'dev', i)),
                            os.path.abspath(os.path.join(a.cohort, 'kit', 'lean', 'CC2Lean.lean')), os.path.abspath(os.path.join(a.out, i)), a.t, a.n)
    rows.append(r)
    print(i, json.dumps(r)[:900], flush=True)
if a.json:
    json.dump(rows, open(a.json, 'w'), indent=1)
