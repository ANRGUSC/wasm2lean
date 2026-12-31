#!/usr/bin/env python3
"""Run `prove contract` on a whole cohort, two functions at a time, 5 minutes and 6 GB each, no retries.

The 5 minutes are for everything together: the refutation from a given input (CC2LEAN_COUNTEREXAMPLES, see search.py), the proof, the search
for a counterexample, the refutation from what it found, and the separate check.  A row has the seconds by stage (`stages`) and their sum (`together`).

python3 bench/contracts/run.py COHORT_DIR WASM_DIR OUT_DIR [-j 2] [-t 300] [--json rows.json] [--no-search] [ID ...]

Every function gets a row, whatever happens, and the rows file is written again after each one.  Rows and output name functions
by id only and give the kind of failure; the prover's own words, which may quote the contract, stay in OUT_DIR/ID/row.json."""
import argparse, json, os, subprocess, sys, threading
from concurrent.futures import ThreadPoolExecutor
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..'))
from wasm2lean import contract, counterexample


def write_rows(path, rows):
    """one step, so that a stopped run leaves a whole file"""
    with open(path + '.new', 'w') as f:
        json.dump([rows[i] for i in sorted(rows)], f, indent=1)
    os.replace(path + '.new', path)


KINDS = [('time limit', 'time limit'), ('error:', 'error in the runner'), ('import:', 'the module cannot be imported'), ('start function', 'the module has a start function'),
         ('does not export', 'a symbol is missing'), ('does not compile', 'the contract does not compile'), ('separate check', 'the separate check refused the proof'),
         ('leaf open', 'a case stays open'), ('memory', 'memory limit'), ('too many splits', 'too many splits'), ('no bound', 'no bound for a length'),
         ('too short', 'an address depends on more than the prover can split'), ('breaks its documentation', 'breaks its documentation'),
         ('not confirmed', 'a counterexample was not confirmed'), ('no counterexample', 'no counterexample'),
         ('no time left', 'no time left'), ('no intended input', 'no intended input was run'), ('search:', 'the search stopped'),
         ('not admitted', 'the input is not admitted'), ('does not return in the model', 'the run does not return in the model'),
         ('does not break the postcondition', 'the outcome does not break the postcondition in Lean')]


def kind(cause):
    """the cause of a failure without anything of the function or the contract"""
    return next((k for w, k in KINDS if w in cause), 'the proof fails') if cause else ''


def commit():
    g = lambda *a: subprocess.run(['git', '-C', os.path.dirname(os.path.abspath(__file__)), *a], capture_output=True, text=True).stdout.strip()
    return g('rev-parse', 'HEAD') + ('+changes' if g('status', '--porcelain', '--untracked-files=no') else '')


def each(ids, work, raw, jobs, path=None, limit=300):
    """`work(id)` for all ids: a row for each, an exception is a row too, and rows are written as they finish"""
    rev = commit()
    rows, lock = {}, threading.Lock()
    if path and os.path.exists(path):
        os.remove(path)          # no row of an earlier run

    def one(i):
        try:
            r = work(i)
            if not isinstance(r, dict) or 'label' not in r:
                raise RuntimeError('no result')
        except (Exception, SystemExit) as e:
            r = {'id': i, 'label': 'inconclusive', 'cause': 'error: %r' % e}
        cause = r.get('cause') or ''
        os.makedirs(os.path.join(raw, i), exist_ok=True)
        with open(os.path.join(raw, i, 'row.json'), 'w') as f:
            json.dump(r, f, indent=1)
        why, look = r.get('refute_cause'), r.get('search')
        r = {k: r[k] for k in ('label', 'sha256', 'seconds', 'cpu', 'rss_mb', 'premises', 'not_start_data', 'written', 'axioms', 'all_lengths', 'tested', 'intended', 'confirmed_by',
                               'input', 'lean_refuted', 'refute_seconds', 'refute_rss_mb', 'stages', 'together', 'peak_mb', 'check_clock') if k in r}
        r = dict(r, id=i, cause=kind(cause), commit=rev, limit=limit)
        if why:
            r['refute_cause'] = kind(why)
        if look:
            r['search'] = dict(look, cause=kind(look.get('cause')))
        with lock:
            rows[i] = r
            print(i, r['label'], r.get('seconds'), r['cause'], flush=True)
            if path:
                write_rows(path, rows)
    with ThreadPoolExecutor(jobs) as ex:
        list(ex.map(one, ids))
    n = {}
    for r in rows.values():
        n[r['label']] = n.get(r['label'], 0) + 1
    print(n)
    return rows


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('cohort'); ap.add_argument('wasm'); ap.add_argument('out'); ap.add_argument('ids', nargs='*')
    ap.add_argument('-j', type=int, default=2); ap.add_argument('-t', type=int, default=300); ap.add_argument('--json')
    ap.add_argument('--side', default='dev', help='folder below contracts/')
    ap.add_argument('--no-search', action='store_true', help='no search for a counterexample when the proof fails')
    a = ap.parse_args()
    ids = a.ids or sorted(os.listdir(os.path.join(a.cohort, 'contracts', a.side)))
    kit = os.path.abspath(os.path.join(a.cohort, 'kit', 'lean', 'CC2Lean.lean'))
    contract.build_prover()
    each(ids, lambda i: counterexample.decide(os.path.join(a.wasm, i + '.wasm'), os.path.abspath(os.path.join(a.cohort, 'contracts', a.side, i)), kit,
                                       os.path.abspath(os.path.join(a.out, i)), a.t, not a.no_search, verbose=True), a.out, a.j, a.json, a.t)


if __name__ == '__main__':
    main()
