#!/usr/bin/env python3
"""Run and combine Rust property checks, keeping all builds of a program together.

Use 'run dev 0' ... 'run dev 15', then 'run heldout 0' ... 'run heldout 3'.
Use 'collect SPLIT DIR --name RUN' with one directory per extracted artifact.
For the manual workflow RUN is rust-SPLIT-RUN_ID. Use a fresh run name when
repeating a study. The default reads the Campaign 2 artifacts. The collector
reads JSON only. It rejects missing/duplicate programs, modules, or comparisons
and mixed commits. No claims are inferred from the benchmark's exit code.
"""
import argparse
from collections import Counter, defaultdict
from itertools import combinations
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
import time

from prove_run import summarize

ROOT = Path(__file__).resolve().parent
COUNTS = {'dev': 16, 'heldout': 4}


def plan(modules, split):
    sizes = Counter()
    for m in modules:
        if m['split'] == split:
            sizes[m['prog']] += m['bytes']
    groups = [[] for _ in range(COUNTS[split])]
    for prog in sorted(sizes, key=lambda p: (-sizes[p], p)):
        min(groups, key=lambda g: sum(sizes[x] for x in g)).append(prog)
    if not all(groups):
        raise ValueError('empty shard')
    return groups


def run(modules, split, index, name):
    out = ROOT / 'results' / name
    if (out / 'results.json').exists():
        raise ValueError('completed run exists, supply a fresh --name')
    programs = plan(modules, split)[index]
    pattern = '^rust/(' + '|'.join(map(re.escape, programs)) + ')/'
    # Building is separate from evaluation. Reproduce the frozen compiler inputs.
    subprocess.run([sys.executable, 'bench/tracks/rust/build.py', '--programs', *programs], check=True)
    subprocess.run(['git', 'diff', '--exit-code', 'HEAD', '--', 'bench', 'lean', 'wasm2lean'], check=True)
    hashes = {m['id']: hashlib.sha256((ROOT / m['wasm']).read_bytes()).hexdigest()
              for m in modules if m['prog'] in programs}
    t0 = time.monotonic()
    subprocess.run([sys.executable, '-u', 'bench/prove_run.py', '--split', split, '--track', 'rust',
                    '--filter', pattern, '--name', name, '-j', '2', '--resume'], check=True)
    (out / 'shard.json').write_text(json.dumps(dict(index=index, programs=programs, sha256=hashes,
                                                    wall=round(time.monotonic() - t0, 1))) + '\n')


def collect(modules, split, folder, name):
    groups = plan(modules, split)
    expected = {m['id']: m for m in modules if m['split'] == split}
    by_prog = defaultdict(list)
    for mid, m in expected.items():
        by_prog[m['prog']].append(mid)
    want_pairs = {(a, b): Counter(e['name'] for e in expected[a]['exports'])
                  for ids in by_prog.values() for a, b in combinations(sorted(ids), 2)}
    mods, pairs, shards, commits, events, watchdog = [], [], [], set(), [], []
    for meta in sorted(folder.rglob('shard.json')):
        s = json.loads(meta.read_text())
        d = json.loads(meta.with_name('results.json').read_text())
        if (d['split'], d['track'], d['run']) != (split, 'rust', name):
            raise ValueError(f'wrong run: {meta}')
        if (not 0 <= s['index'] < len(groups) or s['programs'] != groups[s['index']]
                or set(s['programs']) != {m['prog'] for m in d['modules']}):
            raise ValueError(f'wrong shard membership: {meta}')
        if (set(s['sha256']) != {m['id'] for m in d['modules']}
                or any(not re.fullmatch('[0-9a-f]{64}', h) for h in s['sha256'].values())):
            raise ValueError(f'missing binary hashes: {meta}')
        if split == 'heldout':
            line = meta.with_name('touch.log').read_text().strip()
            if (f'run={name} commit={d["commit"]} dirty=no ' not in line or '\n' in line
                    or f'modules={len(d["modules"])} track=rust kind=properties' not in line):
                raise ValueError(f'bad held-out record: {meta}')
            events.append(line)
        watchdog.extend(meta.with_name('watchdog.log').read_text().splitlines())
        shards.append(s)
        commits.add(d['commit'])
        mods.extend(d['modules'])
        pairs.extend(d['pairs'])
    if len(commits) != 1 or sorted(s['index'] for s in shards) != list(range(len(groups))):
        raise ValueError('incomplete shards or mixed commits')
    if Counter(m['id'] for m in mods) != Counter(expected.keys()):
        raise ValueError('missing, extra or repeated module')
    if Counter((p['a'], p['b']) for p in pairs) != Counter(want_pairs.keys()):
        raise ValueError('missing, extra or repeated build comparison')
    for p in pairs:
        if Counter(e['label'] for e in p['pairs']) != want_pairs[p['a'], p['b']]:
            raise ValueError(f"missing or extra exports in {p['a']} / {p['b']}")
    mods.sort(key=lambda m: m['id'])
    pairs.sort(key=lambda p: (p['a'], p['b']))
    shards.sort(key=lambda s: s['index'])
    commit = commits.pop()
    report = summarize(mods, pairs, f'{split} split of track rust, run {name}, commit {commit[:7]}')
    report += f'\n{len(groups)} independent shards, sum of shard wall times {sum(s["wall"] for s in shards):.0f}s\n'
    out = ROOT / 'results' / name
    out.mkdir(parents=True, exist_ok=True)
    doc = dict(run=name, split=split, track='rust', commit=commit, modules=mods, pairs=pairs, shards=shards)
    if (out / 'results.json').exists() and json.loads((out / 'results.json').read_text()) != doc:
        raise ValueError('refusing to replace an earlier run, supply a fresh --name')
    (out / 'results.json').write_text(json.dumps(doc, indent=1) + '\n')
    (out / 'summary.txt').write_text(report)
    (out / 'watchdog.log').write_text(''.join(line + '\n' for line in sorted(watchdog)))
    if events:
        log = ROOT / 'results' / 'HELDOUT_TOUCHES.log'
        old = set(log.read_text().splitlines())
        with log.open('a') as f:
            for event in sorted(set(events) - old):
                print(event, file=f)
    print(report)


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('action', choices=['run', 'collect'])
    ap.add_argument('split', choices=COUNTS)
    ap.add_argument('part', help='zero-based shard number for run, artifact directory for collect')
    ap.add_argument('--name', help='shared run name for every shard and the collected results')
    args = ap.parse_args()
    mods = json.loads((ROOT / 'tracks/rust/manifest.json').read_text())['modules']
    name = args.name or ('c2-H-rust-props-' + args.split)
    if not re.fullmatch(r'[A-Za-z0-9_-]+', name):
        ap.error('invalid run name')
    if args.action == 'run':
        if not 0 <= int(args.part) < COUNTS[args.split]:
            ap.error('invalid shard index')
        run(mods, args.split, int(args.part), name)
    else:
        collect(mods, args.split, Path(args.part), name)
