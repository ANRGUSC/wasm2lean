#!/usr/bin/env python3
"""Reassemble the full regression after downloading one artifact per group.

  python3 bench/collect_regression.py ARTIFACTS --name NAME

Use a directory with one regression-GROUP subdirectory per extracted artifact.
Validate step coverage and provenance before writing, then recompute all verdicts
from the full command logs. Return a failure even for a known, unchanged miss.
"""
import argparse
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys

from campaign_totals import compare
from regress import STEPS

HERE = Path(__file__).resolve().parent
RESULTS = HERE / 'results'


def collect(folder, name):
    aggregate = name + '-regression'
    steps, files, commits, events = {}, {}, set(), []
    for root in sorted(folder.glob('regression-*')):
        base = root / 'bench' / 'results'
        summary = base / aggregate / 'regression.json'
        report = json.loads(summary.read_text())
        if report['name'] != name:
            raise ValueError(f'unexpected run in {summary}')
        for line in (root / 'touch.log').read_text().splitlines():
            fields = dict(token.split('=', 1) for token in line.split() if '=' in token)
            recorded = fields.get('run', '')
            key = recorded.removeprefix(name + '-')
            if (recorded != name + '-' + key or not key.endswith('heldout') or
                    key not in report['steps'] or fields.get('commit') != report['steps'][key]['commit']
                    or fields.get('filter') != 'None'):
                raise ValueError(f'unrelated or filtered held-out event in {root}')
            events.append(line)
        for key, entry in report['steps'].items():
            if key not in STEPS or key in steps:
                raise ValueError(f'unknown or duplicate step {key}')
            expected = STEPS[key][0].format(n=f'{name}-{key}')
            if entry['command'] != expected:
                raise ValueError(f'command mismatch at {key}')
            if not re.fullmatch(r'[0-9a-f]{40}', entry['commit']):
                raise ValueError(f'invalid commit at {key}')
            log = Path(aggregate) / 'work' / (key + '.log')
            if not (base / log).is_file():
                raise ValueError(f'missing log for {key}')
            files[log] = base / log
            commits.add(entry['commit'])
            steps[key] = entry
            for f in (base / f'{name}-{key}').glob('*'):
                if f.is_file() and f.suffix in ('.json', '.md', '.txt'):
                    files[f.relative_to(base)] = f
    missing = set(STEPS) - set(steps)
    if missing or len(commits) != 1:
        raise ValueError(f'missing steps {sorted(missing)}, commits {sorted(commits)}')
    for key in steps:
        if key.endswith('heldout') and not any(f'run={name}-{key} ' in line for line in events):
            raise ValueError(f'no held-out record for {key}')
    for dest, src in files.items():
        out = RESULTS / dest
        if out.exists() and out.read_bytes() != src.read_bytes():
            raise ValueError(f'run already contains a different {dest}')
    for dest, src in files.items():
        out = RESULTS / dest
        out.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(src, out)
    merged = {'name': name, 'steps': {k: steps[k] for k in STEPS}}
    (RESULTS / aggregate / 'regression.json').write_text(json.dumps(merged, indent=1))
    log = RESULTS / 'HELDOUT_TOUCHES.log'
    new = sorted(set(events) - set(log.read_text().splitlines()))
    with log.open('a') as f:
        for line in new:
            print(line, file=f)
    rc = subprocess.call([sys.executable, HERE / 'regress.py', '--name', name, '--recheck'])
    losses = compare(name)
    return rc or int(losses != 0)


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('folder', type=Path)
    ap.add_argument('--name', required=True)
    args = ap.parse_args()
    if not re.fullmatch(r'[A-Za-z0-9_-]+', args.name):
        ap.error('invalid run name')
    sys.exit(collect(args.folder, args.name))
