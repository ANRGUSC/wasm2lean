"""Rebuild Campaign 2's item table from the original JSON, including first touches.

A row is a benchmark item, not a theorem. Count the intersection of three
verdicts for the same item. Keep reruns, fuzz and unlabelled binaries out.
"""
from collections import Counter
import json
from pathlib import Path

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


def counts(run, split, denominator):
    rows = json.loads((RESULTS / run / 'results.json').read_text())['results']
    seen = set()
    programs = set()
    c = Counter()
    for r in rows:
        if r['split'] != split or r['id'] in seen:
            raise ValueError(f"{run}: wrong split or duplicate {r['id']}")
        programs.add((r['family'], r['prog']))
        seen.add(r['id'])
        for item in r['items'].values():
            outcomes = [item[k] for k in ('lift', 'cert', 'diff')]
            if not all(type(o) is bool for o in outcomes):
                raise ValueError(f"{run}: malformed item {outcomes}")
            c['total'] += 1
            c['lift'] += outcomes[0]
            c['cert'] += outcomes[1]
            c['diff'] += outcomes[2]
            c['pass'] += all(outcomes)
    if c['total'] != denominator:
        raise ValueError(f'{run}: expected {denominator} items, got {c["total"]}')
    return c, programs


def main():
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
