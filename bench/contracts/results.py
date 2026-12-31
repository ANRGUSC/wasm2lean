#!/usr/bin/env python3
"""Merge the rows of run.py, and of search.py if it ran apart, to one scorecard row (format of the cohort's RESULTS.md).

python3 bench/contracts/results.py COHORT_DIR OUT.json --proofs rows.json... --search rows.json... [--agree agree.json --agree-commit REV]

All rows must come from one commit without local changes and from one time limit; a second row for a function is an error.  The time limit is for
everything that was done for a function.  A row whose own stages take more is an error (one second is left for stopping a process).  A row of
search.py adds its seconds to those of the proof attempt, and a contradiction for which the sum is over the limit does not count: the function is
`inconclusive`, time limit.

A scorecard has two classes of proved functions, `unconditional` and `start-data`, and gives their numbers apart (`classes`), never as a sum.  `start-data` is
the label of the separate check for a theorem with one fixed premise (docs/CONTRACTS.md).  `conditional` is a proof with any other premise; it is in neither class.

`agree` is from agree.py,
or, with --agree-from OLD.json, copied from an older scorecard; `agree_commit` is the commit where it was measured."""
import argparse, json, os, sys

ap = argparse.ArgumentParser()
ap.add_argument('cohort'); ap.add_argument('out'); ap.add_argument('--proofs', nargs='+'); ap.add_argument('--search', nargs='*', default=[])
ap.add_argument('--agree'); ap.add_argument('--agree-from'); ap.add_argument('--agree-commit', required=True); ap.add_argument('--side', default='dev')
a = ap.parse_args()
old = json.load(open(a.agree_from)) if a.agree_from else {'functions': {}}
agree = json.load(open(a.agree)) if a.agree else {i: r.get('agree') for i, r in old['functions'].items()}


def load(paths):
    rows = {}
    for p in paths:
        for r in json.load(open(p)):
            if r['id'] in rows:
                sys.exit('two rows for ' + r['id'])
            rows[r['id']] = r
    return rows


proofs, search = load(a.proofs), load(a.search)
revs = {(r['commit'], r['limit']) for r in [*proofs.values(), *search.values()]}
if len(revs) != 1 or '+' in list(revs)[0][0]:
    sys.exit('the rows are not from one clean commit with one limit: %s' % revs)
limit = list(revs)[0][1]


def together(*rows):
    """the seconds of all stages of a function, held to the limit"""
    if any('together' not in r for r in rows):
        sys.exit('a row does not say what its stages took: ' + rows[0]['id'])
    for r in rows:
        if r['together'] > limit + 1:
            sys.exit('%s took %s s together, over the limit of %s s' % (r['id'], r['together'], limit))
    return round(sum(r['together'] for r in rows), 1)


f = {}
for i in sorted(os.listdir(os.path.join(a.cohort, 'contracts', a.side))):
    r = proofs.get(i, {'label': 'inconclusive', 'cause': 'no proof attempt'})
    good = r['label'] in ('unconditional', 'start-data', 'conditional')
    f[i] = {'import': r['label'] != 'unsupported', 'agree': agree.get(i), 'admitted': 200 if r['label'] == 'unconditional' else 0, 'label': r['label'],
            'cause': '' if good else r['cause'], 'seconds': r.get('seconds')}
    s = r if r['label'] == 'contradicted' and search.get(i, {}).get('label') != 'contradicted' else search.get(i, {})
    if 'commit' in r and not r['cause'].startswith('error'):
        f[i].update(stages=r['stages'], together=together(r), peak_mb=r.get('peak_mb'))
    if good:
        f[i].update(premises=r['premises'], written=r['written'])
        if r['label'] == 'conditional':
            f[i]['not_start_data'] = r['not_start_data']
    if s.get('label') == 'contradicted':
        if good:
            sys.exit('proved and contradicted: ' + i)
        if s is not r:
            t = together(*([r, s] if 'commit' in r else [s]))
            f[i].update(seconds=t, together=t, stages={k: round(r.get('stages', {}).get(k, 0) + s['stages'].get(k, 0), 1) for k in {**r.get('stages', {}), **s['stages']}},
                        peak_mb=max(r.get('peak_mb') or 0, s.get('peak_mb') or 0) or None)
            if t > limit:
                f[i].update(label='inconclusive', cause='time limit: a contradiction was found, but proof attempt and search together are over it')
                continue
        f[i].update(label='contradicted', admitted=0, lean_refuted=bool(s.get('lean_refuted')), refute_seconds=s.get('refute_seconds'), refute_mb=s.get('refute_rss_mb'), input=s.get('input'),
                    cause='the original code breaks its documentation on an intended input; ' + (
                        'Lean proves the negation of the contract' if s.get('lean_refuted') else 'confirmed in Node and in the model, no Lean proof of the negation'))
supplied = sorted(i for i, r in f.items() if r.get('input') == 'given')
n = {}
for r in f.values():
    n[r['label']] = n.get(r['label'], 0) + 1
classes = {'unconditional': n.get('unconditional', 0), 'start-data': n.get('start-data', 0), 'refuted in Lean': sum(bool(r.get('lean_refuted')) for r in f.values()),
           'not counted: conditional': n.get('conditional', 0)}
row = {'scorecard': 1.1, 'scorecard_adopted': '2026-12-31', 'scorecard_note': 'version 1.1 added the class start-data after development results had been seen',
       'classes': classes, 'tool': 'Wasm2Lean', 'profile': 'Wasm core 1.0', 'side': 'development' if a.side == 'dev' else a.side, 'commit': list(revs)[0][0],
       'limit_seconds': limit, 'limit_holds_for': 'proof, search, refutation and the separate check together',
       'command': ('CC2LEAN_COUNTEREXAMPLES=FILE ' if supplied else '') + 'python3 bench/contracts/run.py' + ('; python3 bench/contracts/search.py' if search else ''), 'functions': f}
row['agree_commit'] = a.agree_commit
if supplied:
    row['given_inputs'] = {'functions': supplied, 'note': 'These were refuted from an input that was supplied in FILE (`input` is `given`). How that input was found is not on '
                                                          'the clock, and without FILE the result can differ. An input with `search` was found inside the limit.'}
json.dump(row, open(a.out, 'w'), indent=1)
print(n)
print(', '.join('%s %d' % x for x in classes.items()))
