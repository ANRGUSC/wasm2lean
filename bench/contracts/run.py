#!/usr/bin/env python3
"""Run `prove contract` on a whole cohort, two functions at a time, 5 minutes and 6 GB each, no retries.

python3 bench/contracts/run.py COHORT_DIR WASM_DIR OUT_DIR [-j 2] [-t 300] [--json rows.json] [ID ...]"""
import argparse, json, os, sys, time
from concurrent.futures import ThreadPoolExecutor
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..'))
from wasm2lean import contract

ap = argparse.ArgumentParser()
ap.add_argument('cohort'); ap.add_argument('wasm'); ap.add_argument('out'); ap.add_argument('ids', nargs='*')
ap.add_argument('-j', type=int, default=2); ap.add_argument('-t', type=int, default=300); ap.add_argument('--json')
a = ap.parse_args()
ids = a.ids or sorted(os.listdir(os.path.join(a.cohort, 'contracts', 'dev')))
kit = os.path.abspath(os.path.join(a.cohort, 'kit', 'lean', 'CC2Lean.lean'))


def one(i):
    try:
        os.environ.setdefault('W2L_TMAX', str(a.t - 20)); r = contract.prove(os.path.join(a.wasm, i + '.wasm'), os.path.abspath(os.path.join(a.cohort, 'contracts', 'dev', i)), kit,
                           os.path.abspath(os.path.join(a.out, i)), a.t, verbose=True)
    except Exception as e:
        r = {'id': i, 'label': 'inconclusive', 'cause': 'error: %r' % e}
    print(i, r['label'], r.get('seconds'), r.get('cause', '')[:160], flush=True)
    return r


with ThreadPoolExecutor(a.j) as ex:
    rows = list(ex.map(one, ids))
n = {}
for r in rows:
    n[r['label']] = n.get(r['label'], 0) + 1
print(n)
if a.json:
    json.dump(rows, open(a.json, 'w'), indent=1)
