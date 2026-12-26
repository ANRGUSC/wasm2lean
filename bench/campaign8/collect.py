#!/usr/bin/env python3
"""Recount a sweep.

    collect.py --logs LOG... --commit SHA --run URL --out bench/evidence/campaign8-dev.json
    collect.py --check bench/evidence/campaign8-dev.json bench/evidence/campaign8-heldout.json bench/evidence/campaign8-holdout8.json

The first form reads the `W3ROW` lines of the job logs. Both forms take the denominators from the
frozen reports, so a missing, repeated or unknown row is an error. The second form also compares
every number between `<!-- c8:... -->` marks in the documents with the evidence.
"""
import argparse
from collections import Counter
import json
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from bench.campaign8 import cohort  # noqa: E402
BENCH = ROOT / 'bench'
DOCS = [ROOT / 'docs' / 'RUST_COVERAGE.md', BENCH / 'loop-frozen' / 'README.md', BENCH / 'CAMPAIGN8.md',
        ROOT / 'CHANGELOG.md', ROOT / 'README.md', ROOT / 'docs' / 'EVIDENCE_0.3.md', ROOT / 'docs' / 'UNSUPPORTED.md']


def frozen(name, kinds):
    """identities of the rows that a sweep must cover"""
    return {(source, *r[:3]): r[3] for source in ('orig', 'rust') for r in cohort.load(source, name)[0] if r[3] in kinds}


def build(key):
    c = key.rsplit('/', 1)[-1]
    return 'O0' if c.endswith('-O0') else 'Binaryen(O0)' if c == 'wopt-O3' else 'optimised'


def pair_class(a, b):
    return ' / '.join(sorted((build(a), build(b))))


def count(rows, proved):
    """numbers for the documents: name -> (proved, all)

    A plain name counts class S2 alone (in S2, `no assumption` are the rows for every starting state).
    `S3` and `S4` count that class alone, `to S3` and `to S4` everything up to it."""
    out = {}

    def add(name, ok):
        n = out.setdefault(name, [0, 0])
        n[0] += ok
        n[1] += 1
    for key, kind in rows.items():
        source, a, b, _ = key
        r = proved.get(key, {})
        cls, plain = r.get('cls', 'S2') if r else '', r.get('mode') == 'any' and not r.get('own_table')
        for name in (kind, '%s:%s' % (kind, source), '%s:%s:%s' % (kind, source, pair_class(a, b))):
            add(name, cls == 'S2')
            for c in ('S3', 'S4'):
                add('%s:%s' % (name, c), cls == c)
                add('%s:to %s' % (name, c), '' < cls <= c)
        for name in (kind, '%s:%s' % (kind, source)):
            add('%s:no assumption' % name, cls == 'S2' and plain)
            add('%s:stack' % name, 'slots' in r)
            add('%s:calls' % name, bool(r.get('calls')))
            # rows with a frame or with matched calls; for how many of them some concrete run met every premise,
            # and for how many such a run also went round a loop or into a call
            seen = r.get('premises') or {}
            add('%s:premises' % name, bool(seen))
            add('%s:premises met' % name, seen.get('met', 0) > 0)
            add('%s:premises met in a loop' % name, seen.get('laps', 0) > 0)
    return out


def gather(logs, rows):
    got, modules = {}, {}
    for log in logs:
        for line in Path(log).read_text(errors='replace').splitlines():
            m = re.search(r'MODULE (\S+) ([0-9a-f]{64})$', line)
            if m and modules.setdefault(m[1], m[2]) != m[2]:
                raise SystemExit('two builds of ' + m[1])
            if 'W3ROW {' in line:
                r = json.loads(line[line.index('W3ROW {') + 6:])
                key = r['source'], r['a'], r['b'], r['label']
                if key in got:
                    raise SystemExit('repeated row in the logs: %s' % (key,))
                if rows.get(key) != r['kind']:
                    raise SystemExit('a row that the frozen report does not have: %s' % (key,))
                got[key] = r
    missing = set(rows) - set(got)
    if missing:
        raise SystemExit('%d rows are missing, such as %s' % (len(missing), sorted(missing)[0]))
    lost = {k for r in got.values() for k in (r['a'], r['b'])} - set(modules)
    if lost:
        raise SystemExit('no digest of ' + sorted(lost)[0])
    return got, modules


def check(path):
    e = json.loads(Path(path).read_text())
    rows = frozen(e['cohort'], e['kinds'])
    proved = {tuple(r['row']): r for r in e['proved']}
    if len(proved) != len(e['proved']) or not set(proved) <= set(rows):
        raise SystemExit('%s: repeated or unknown rows' % path)
    if {k for r in proved for k in r[1:3]} - set(e.get('modules', {})) and e.get('modules') is not None:
        raise SystemExit('%s: a proved row without the digest of its module' % path)
    now = {k: list(v) for k, v in count(rows, proved).items()}
    if now != e['counts'] or sum(e['open'].values()) + len(proved) + e['rejected'] != len(rows):
        raise SystemExit('%s: the counts do not follow from the rows' % path)
    return e


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--logs', nargs='+')
    ap.add_argument('--cohort', default='dev')
    ap.add_argument('--kinds', default='looping,loop-free')
    ap.add_argument('--commit')
    ap.add_argument('--run', nargs='+')
    ap.add_argument('--out')
    ap.add_argument('--check', nargs='+')
    o = ap.parse_args()
    if o.check:
        ev = {}
        for p in o.check:
            if 'schema' in json.loads(Path(p).read_text()):
                continue                    # another kind of evidence with a name like ours
            e = check(p)
            if e['cohort'] in ev:
                raise SystemExit('%s: a second file for the cohort %s' % (p, e['cohort']))
            ev[e['cohort']] = e['counts']
        n = 0
        for doc in DOCS:
            if doc.exists():
                for cohort, name, a, b in re.findall(r'<!-- c8:(\w+):(.+?) -->([\d,]+) / ([\d,]+)', doc.read_text()):
                    n += 1
                    if cohort not in ev:
                        raise SystemExit('%s: no evidence was given for the cohort %s' % (doc.name, cohort))
                    if ev[cohort][name] != [int(a.replace(',', '')), int(b.replace(',', ''))]:
                        raise SystemExit('%s: %s %s is %s' % (doc.name, cohort, name, ev[cohort][name]))
        print('evidence recounted; %d numbers in the documents agree' % n)
        return
    kinds = o.kinds.split(',')
    rows = frozen(o.cohort, kinds)
    got, modules = gather(o.logs, rows)
    proved = {k: r for k, r in got.items() if r['status'] == 'proved'}
    why = Counter()
    for k, r in got.items():
        if r['status'] == 'open':
            w = list(r['reason'].values())[-1]      # what stopped the search for the weakest class
            why[re.sub(r'\d+', 'N', next(iter(w.values())) if isinstance(w, dict) else str(w))] += 1
    e = dict(cohort=o.cohort, kinds=kinds, commit=o.commit, runs=o.run,
             counts={k: list(v) for k, v in count(rows, proved).items()},
             rejected=sum(r['status'] == 'rejected' for r in got.values()), open=dict(why.most_common()),
             proved=[dict(row=list(k), cls=r['cls'], mode=r['mode'], own_table=r['own_table'], cuts=r['cuts'], frame=r.get('frame', 0), file=r['file'],
                          **({'premises': r['premises']} if r.get('premises') else {}),
                          **({k: r[k] for k in ('slots', 'calls', 'stack_room')} if r.get('framed') == 'both' else {}))
                     for k, r in sorted(proved.items())],
             modules=dict(sorted(modules.items())))
    text = json.dumps(e, indent=0, ensure_ascii=False)
    Path(o.out).write_text(re.sub(r'\n(?=["\d\]}])(?!"(cohort|kinds|commit|runs|counts|rejected|open|proved|modules)")', '', text) + '\n')
    check(o.out)
    for k, v in e['counts'].items():
        print(k, *v)
    print('rejected by Lean', e['rejected'], '\nopen', e['open'])


if __name__ == '__main__':
    main()
