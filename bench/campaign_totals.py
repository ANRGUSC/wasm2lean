"""Rebuild Campaign 2's item table from the original JSON, including first touches.

A row is a benchmark item, not a theorem. Count the intersection of three
verdicts for the same item. Keep reruns, fuzz and unlabelled binaries out.
"""
import argparse
from collections import Counter
import json
from pathlib import Path
import re

RESULTS = Path(__file__).resolve().parent / 'results'
# (development run, first held-out run, fixed denominators)
RUNS = {
    'Corpus': ('c2-E3-dev', 'heldout-first-touch', 1133, 228),
    'Floats': ('c2-B-floats-dev', 'c2-B-floats-heldout', 1049, 266),
    'WASI': ('c2-F2-wasi-dev', 'c2-F2-wasi-heldout', 292, 62),
    'Linked programs': ('c2-G3-multi-dev', 'c2-G-multi-heldout', 261, 73),
    'Rust': ('c2-H-rust-dev', 'c2-H-rust-heldout', 995, 230),
    'Rust WASI': ('c2-H-rustwasi-dev-01', 'c2-H-rustwasi-heldout', 408, 105),
    'Generated large': ('c2-C2-large-dev', 'c2-C2-large-heldout', 15586, 3359),
}


PREFIX = {'Corpus': '', 'Floats': 'floats-', 'WASI': 'wasi-', 'Linked programs': 'multi-',
          'Rust': 'rust-', 'Rust WASI': 'rustwasi-', 'Generated large': 'large-'}
METRICS = ('lift', 'cert', 'diff')


def read_items(run, split, denominator, commit=None):
    doc = json.loads((RESULTS / run / 'results.json').read_text())
    if doc.get('run', run) != run or doc.get('split', split) != split:
        raise ValueError(f'{run}: inconsistent run or split')
    if commit is not None:
        # link.py and wasi.py store a short revision instead of the run name.
        if 'commit' in doc and doc['commit'] not in (commit, commit[:7]):
            raise ValueError(f'{run}: inconsistent commit')
        if 'run' not in doc and 'commit' not in doc:
            raise ValueError(f'{run}: missing provenance')
    items = {}
    seen = set()
    programs = set()
    for r in doc['results']:
        if r['split'] != split or r['id'] in seen:
            raise ValueError(f"{run}: wrong split or duplicate {r['id']}")
        programs.add((r['family'], r['prog']))
        seen.add(r['id'])
        if not r['items']:
            raise ValueError(f"{run}: empty module {r['id']}")
        for name, item in r['items'].items():
            outcomes = tuple(item[k] for k in METRICS)
            if not all(type(o) is bool for o in outcomes):
                raise ValueError(f"{run}: malformed item {outcomes}")
            key = (r['id'], name, r['family'], r['prog'], r['cfg'], item.get('vectors'))
            items[key] = outcomes
    if len(items) != denominator:
        raise ValueError(f'{run}: expected {denominator} items, got {len(items)}')
    return items, programs


def counts(run, split, denominator):
    items, programs = read_items(run, split, denominator)
    c = Counter(total=len(items))
    for outcomes in items.values():
        for metric, passed in zip(METRICS, outcomes):
            c[metric] += passed
        c['pass'] += all(outcomes)
    return c, programs


def changes(before, after):
    """Check identity before comparing. An improvement cannot offset a loss."""
    if before.keys() != after.keys():
        missing = list(before.keys() - after.keys())[:3]
        extra = list(after.keys() - before.keys())[:3]
        raise ValueError(f'item or vector count changed: missing {missing}, extra {extra}')
    gains, losses = [], []
    for key, outcomes in before.items():
        for metric, old, new in zip(METRICS, outcomes, after[key]):
            if old != new:
                (gains if new else losses).append((key[0], key[1], metric))
    return gains, losses


def compare(name):
    """Compare the 13 main splits exercised by the 31-step regression."""
    report = json.loads((RESULTS / (name + '-regression') / 'regression.json').read_text())
    if report['name'] != name:
        raise ValueError('wrong regression report')
    commits = {step['commit'] for step in report['steps'].values()}
    if len(commits) != 1 or not re.fullmatch('[0-9a-f]{40}', next(iter(commits))):
        raise ValueError('missing or mixed regression revisions')
    commit = commits.pop()
    total = gained = lost = 0
    for track, (dev, held, n, m) in RUNS.items():
        for split, original, size in [('dev', dev, n), ('heldout', held, m)]:
            step = PREFIX[track] + split
            if step == 'large-heldout':
                continue  # this first-touch run has no step in regress.py
            if step not in report['steps']:
                raise ValueError(f'missing step {step}')
            before, _ = read_items(original, split, size)
            after, _ = read_items(name + '-' + step, split, size, commit)
            gains, losses = changes(before, after)
            print(f'{step:18s} {size:5d} items  +{len(gains)}  -{len(losses)}')
            for label, rows in [('gained', gains), ('lost', losses)]:
                for module, case, metric in rows[:10]:
                    print(f'  {label} {metric}: {module} [{case}]')
            total += size
            gained += len(gains)
            lost += len(losses)
    print(f'{commit[:7]}: {total} items, {total * len(METRICS)} verdicts, {gained} gains, {lost} losses')
    return lost


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--compare', metavar='NAME', help='compare item verdicts in a full regression to the frozen runs')
    args = ap.parse_args()
    if args.compare is not None:
        if not re.fullmatch(r'[A-Za-z0-9_-]+', args.compare):
            ap.error('invalid regression name')
        raise SystemExit(1 if compare(args.compare) else 0)
    print('| Track | Dev | Held-out, first run | Lifted | Certified | Agree | All three |')
    print('|---|---:|---:|---:|---:|---:|---:|')
    total = Counter()
    for track, (dev, held, n, m) in RUNS.items():
        d, dprogs = counts(dev, 'dev', n)
        h, hprogs = counts(held, 'heldout', m)
        if dprogs & hprogs:
            raise ValueError(f'{track}: program appears on both sides')
        c = d + h
        total += c
        print(f'| {track} | [{d["pass"]:,} / {n:,}](results/{dev}/summary.txt) | '
              f'[{h["pass"]:,} / {m:,}](results/{held}/summary.txt) | '
              f'{c["lift"]:,} | {c["cert"]:,} | {c["diff"]:,} | {c["pass"]:,} / {n+m:,} |')
        if track == 'Generated large':
            other = total - c
            print(f'| Excluding generated large | | | {other["lift"]:,} | {other["cert"]:,} | '
                  f'{other["diff"]:,} | **{other["pass"]:,} / {other["total"]:,}** |')
    print(f'| All tracks | | | {total["lift"]:,} | {total["cert"]:,} | {total["diff"]:,} | '
          f'**{total["pass"]:,} / {total["total"]:,}** |')


if __name__ == '__main__':
    main()
