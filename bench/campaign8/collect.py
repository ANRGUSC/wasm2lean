#!/usr/bin/env python3
"""Recount a sweep.

    collect.py --logs LOG... --commit SHA --run URL --out bench/evidence/campaign8-dev.json
    collect.py --check bench/evidence/campaign8-*.json

The first form reads the `W3ROW` lines of the job logs. Both forms take the denominators from the
frozen reports, so a missing, repeated or unknown row is an error. The second form also compares
every number between `<!-- c8:... -->` marks in the documents with the evidence.
"""
import argparse
from collections import Counter
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[2]
BENCH = ROOT / 'bench'
REPORTS = {'orig': 'full-50593723134-props-%s', 'rust': 'c2-H-rust-props-%s'}
DOCS = [ROOT / 'docs' / 'RUST_COVERAGE.md', BENCH / 'loop-frozen' / 'README.md', BENCH / 'CAMPAIGN8.md']


def frozen(cohort, kinds):
    """identities of the rows that a sweep must cover"""
    out = {}
    for source, name in REPORTS.items():
        report = json.loads((BENCH / 'results' / (name % cohort) / 'results.json').read_text())
        for t in report['pairs']:
            for p in t['pairs']:
                if p['kind'] in kinds and (source == 'rust' or p['kind'] == 'looping'):
                    key = source, t['a'], t['b'], p['label']
                    if key in out:
                        raise SystemExit('repeated row in the report: %s' % (key,))
                    out[key] = p['kind']
    return out


def build(key):
    c = key.rsplit('/', 1)[-1]
    return 'O0' if c.endswith('-O0') else 'Binaryen(O0)' if c == 'wopt-O3' else 'optimised'


def pair_class(a, b):
    return ' / '.join(sorted((build(a), build(b))))


def count(rows, proved):
    """numbers for the documents: name -> (proved, all)"""
    out = {}

    def add(name, ok):
        n = out.setdefault(name, [0, 0])
        n[0] += ok
        n[1] += 1
    for key, kind in rows.items():
        source, a, b, _ = key
        ok = key in proved
        mode = proved.get(key, {}).get('mode', '')
        add('%s' % kind, ok)
        add('%s:%s' % (kind, source), ok)
        add('%s:%s:%s' % (kind, source, pair_class(a, b)), ok)
        add('%s:no assumption' % kind, ok and mode == 'any' and not proved[key].get('own_table'))
        add('%s:%s:no assumption' % (kind, source), ok and mode == 'any' and not proved[key].get('own_table'))
    return out


def gather(logs, rows):
    got = {}
    for log in logs:
        for line in Path(log).read_text(errors='replace').splitlines():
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
    return got


def check(path):
    e = json.loads(Path(path).read_text())
    rows = frozen(e['cohort'], e['kinds'])
    proved = {tuple(r['row']): r for r in e['proved']}
    if len(proved) != len(e['proved']) or not set(proved) <= set(rows):
        raise SystemExit('%s: repeated or unknown rows' % path)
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
            e = check(p)
            ev[e['cohort']] = e['counts']
        n = 0
        for doc in DOCS:
            if doc.exists():
                for cohort, name, a, b in re.findall(r'<!-- c8:(\w+):(.+?) -->([\d,]+) / ([\d,]+)', doc.read_text()):
                    n += 1
                    if ev[cohort][name] != [int(a.replace(',', '')), int(b.replace(',', ''))]:
                        raise SystemExit('%s: %s %s is %s' % (doc.name, cohort, name, ev[cohort][name]))
        print('evidence recounted; %d numbers in the documents agree' % n)
        return
    kinds = o.kinds.split(',')
    rows = frozen(o.cohort, kinds)
    got = gather(o.logs, rows)
    proved = {k: r for k, r in got.items() if r['status'] == 'proved'}
    why = Counter()
    for k, r in got.items():
        if r['status'] == 'open':
            w = r['reason']
            why[re.sub(r'\d+', 'N', next(iter(w.values())))] += 1
    e = dict(cohort=o.cohort, kinds=kinds, commit=o.commit, runs=o.run,
             counts={k: list(v) for k, v in count(rows, proved).items()},
             rejected=sum(r['status'] == 'rejected' for r in got.values()), open=dict(why.most_common()),
             proved=[dict(row=list(k), mode=r['mode'], own_table=r['own_table'], cuts=r['cuts'], file=r['file'])
                     for k, r in sorted(proved.items())])
    text = json.dumps(e, indent=0, ensure_ascii=False)
    Path(o.out).write_text(re.sub(r'\n(?=["\d\]}])(?!"(cohort|kinds|commit|runs|counts|rejected|open|proved)")', '', text) + '\n')
    check(o.out)
    for k, v in e['counts'].items():
        print(k, *v)
    print('rejected by Lean', e['rejected'], '\nopen', e['open'])


if __name__ == '__main__':
    main()
