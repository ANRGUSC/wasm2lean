#!/usr/bin/env python3
"""Search counterexamples for a cohort: python3 bench/contracts/search.py COHORT_DIR WASM_DIR OUT_DIR [-j 2] [-t 300] [--json rows.json] [ID ...]

For every input that breaks a contract, Lean then proves the negation of the contract (`lean_refuted` in the row, with `refute_seconds`
and `refute_rss_mb`).  CC2LEAN_COUNTEREXAMPLES names a JSON file with given inputs, {id: {"scalars": [...], "regions": [[byte, ...], ...]}};
such an input goes to Lean first, and the search runs only if Lean does not prove the negation from it.
`run.py` does all this too, after or before the proof as its row needs, in one time limit with the proof.  This command is for a search alone:
its limit holds for search and refutation together, and its seconds come on top of those of a proof attempt that was made elsewhere.
The inputs that were found are in OUT_DIR/ID/row.json only.  Keep that folder out of the repository.  An error in one function is a row, not the end of the run."""
import argparse, os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from run import each
from wasm2lean import contract, counterexample


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('cohort'); ap.add_argument('wasm'); ap.add_argument('out'); ap.add_argument('ids', nargs='*')
    ap.add_argument('-j', type=int, default=2); ap.add_argument('-t', type=int, default=300); ap.add_argument('-n', type=int, default=20000); ap.add_argument('--json')
    ap.add_argument('--side', default='dev', help='folder below contracts/')
    a = ap.parse_args()
    contract.build_prover()
    each(a.ids or sorted(os.listdir(os.path.join(a.cohort, 'contracts', a.side))),
         lambda i: counterexample.contradict(os.path.abspath(os.path.join(a.wasm, i + '.wasm')), os.path.abspath(os.path.join(a.cohort, 'contracts', a.side, i)),
                                       os.path.abspath(os.path.join(a.cohort, 'kit', 'lean', 'CC2Lean.lean')), os.path.abspath(os.path.join(a.out, i)), a.t, a.n),
         a.out, a.j, a.json, a.t)


if __name__ == '__main__':
    main()
