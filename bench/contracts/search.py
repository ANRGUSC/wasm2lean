#!/usr/bin/env python3
"""Search counterexamples for a cohort: python3 bench/contracts/search.py COHORT_DIR WASM_DIR OUT_DIR [-j 2] [-t 300] [--json rows.json] [ID ...]

The inputs that were found are in OUT_DIR/ID/row.json only.  Keep that folder out of the repository.  An error in one function is a row, not the end of the run."""
import argparse, os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from run import each
from wasm2lean import counterexample


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('cohort'); ap.add_argument('wasm'); ap.add_argument('out'); ap.add_argument('ids', nargs='*')
    ap.add_argument('-j', type=int, default=2); ap.add_argument('-t', type=int, default=300); ap.add_argument('-n', type=int, default=20000); ap.add_argument('--json')
    ap.add_argument('--side', default='dev', help='folder below contracts/')
    a = ap.parse_args()
    each(a.ids or sorted(os.listdir(os.path.join(a.cohort, 'contracts', a.side))),
         lambda i: counterexample.find(os.path.abspath(os.path.join(a.wasm, i + '.wasm')), os.path.abspath(os.path.join(a.cohort, 'contracts', a.side, i)),
                                       os.path.abspath(os.path.join(a.cohort, 'kit', 'lean', 'CC2Lean.lean')), os.path.abspath(os.path.join(a.out, i)), a.t, a.n),
         a.out, a.j, a.json, a.t)


if __name__ == '__main__':
    main()
