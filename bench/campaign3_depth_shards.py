#!/usr/bin/env python3
"""Run and validate all frozen Rust call-depth repeats, retaining open targets.

Use the same 16 development and four held-out shards as rust_shards.py. Each
artifact includes the actual binaries, so the collector can re-check their
frozen digests and independently derive the expected proof names and budgets.
The collector audits receipts, not proof terms. Lean checks each shard.
"""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from campaign3_rust_depth import classify, depth, frozen
from rust_shards import COUNTS, plan


def groups(split):
    return plan(json.loads((HERE / 'tracks/rust/manifest.json').read_text())['modules'], split)


def shard_name(run, split, index):
    return f'depth-{run}-{split}-{index}'


def run_shard(directory, run, split, index):
    programs = groups(split)[index]
    name = shard_name(run, split, index)
    out = directory / name
    out.mkdir(parents=True, exist_ok=False)
    subprocess.run([sys.executable, HERE / 'tracks/rust/build.py', '--programs', *programs], check=True)
    subprocess.run(['git', 'diff', '--exit-code', 'HEAD', '--', 'wasm2lean', 'lean', 'bench'],
                   cwd=HERE.parent, check=True)
    touches = HERE / 'results/HELDOUT_TOUCHES.log'
    before = touches.stat().st_size
    try:
        subprocess.run([sys.executable, HERE / 'campaign3_rust_depth.py', '--programs', *programs,
                        '--split', split, '--report', out / (name + '.json')], check=True)
    finally:
        if split == 'heldout':
            (out / 'touch.log').write_bytes(touches.read_bytes()[before:])
    _, items = frozen(split, programs)
    for _, module in items:
        shutil.copyfile(HERE / module['wasm'], out / Path(module['wasm']).name)


def validate_row(row, baseline, module, raw):
    """Reject missing, extra or mislabeled proof receipts, even if totals agree."""
    if row['id'] != module['id'] or 'error' in row:
        raise ValueError(f"module missing or failed: {module['id']}")
    if sha256(raw).hexdigest() != module['sha256'] or row['sha256'] != module['sha256']:
        raise ValueError('module digest mismatch')
    targets = {int(f): v for f, v in baseline['functions'].items() if v['kind'] == 'loop-free'}
    old = {f for f, v in targets.items() if baseline['certified']
           and classify(v.get('terminates', {})) == 'proved:kernel'}
    candidates = depth.plan(depth.ModuleLifter(raw, 'Receipt').m)
    bounds = {str(f): c.depth for f, c in candidates.items()}
    if not set(candidates) <= set(targets) or row['targets'] != len(targets):
        raise ValueError('target identity drift')
    if any(targets[f]['attempted'] and targets[f]['fuel'] != c.depth for f, c in candidates.items()):
        raise ValueError('historical budget drift')
    if (row['verified'] != bounds or any(type(d) is not int for d in row['verified'].values())
            or row['unresolved'] != sorted(set(targets) - candidates.keys())):
        raise ValueError('missing, extra or mislabeled function')
    if row['new'] != len(candidates.keys() - old) or row['historical_kernel'] != len(old):
        raise ValueError('inconsistent comparison to frozen proofs')
    if not depth.C.audit_clean(row['audit']) or row['audit']['theorems'] < len(bounds) + 1:
        raise ValueError('missing or tainted kernel audit')


def validate_report(report, name, split, commit, lock, items, directory):
    if (report['source'] != lock['report_sha256'] or report['split'] != split
            or report['commit'] != commit or report['dirty'] is not False or report['complete'] is not True):
        raise ValueError(f'incomplete or mixed receipt: {name}')
    rows = report['modules']
    if len(rows) != len(items):
        raise ValueError('incomplete module set')
    for row, (baseline, module) in zip(rows, items):
        raw = (directory / Path(module['wasm']).name).read_bytes()
        validate_row(row, baseline, module, raw)
    for field, count in [('denominator', sum(r['targets'] for r in rows)),
                         ('verified', sum(len(r['verified']) for r in rows)),
                         ('new', sum(r['new'] for r in rows))]:
        if report[field] != count:
            raise ValueError('inconsistent shard totals')
    if split == 'heldout':
        lines = (directory / 'touch.log').read_text().splitlines()
        if len(lines) != 1 or not lines[0].endswith(
                f' run={name} commit={commit} dirty=no modules={len(items)} track=rust kind=depth-repeat'):
            raise ValueError('missing or inconsistent held-out repeat log')
    return rows


def collect(directory, run):
    commit = subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=HERE, text=True).strip()
    summary = {'run': run, 'commit': commit, 'property': 'exclusion of fuel exhaustion', 'splits': {}}
    expected = {shard_name(run, s, i) for s, n in COUNTS.items() for i in range(n)}
    if {p.name for p in directory.iterdir()} != expected:
        raise ValueError('unexpected shard set')
    for split in COUNTS:
        rows = []
        for index, programs in enumerate(groups(split)):
            name = shard_name(run, split, index)
            path = directory / name
            report = json.loads((path / (name + '.json')).read_bytes())
            lock, items = frozen(split, programs)
            rows.extend(validate_report(report, name, split, commit, lock, items, path))
        lock, full = frozen(split, None)
        if sorted(r['id'] for r in rows) != sorted(m['id'] for m, _ in full):
            raise ValueError('incomplete or overlapping shards')
        total = sum(r['targets'] for r in rows)
        proved = sum(len(r['verified']) for r in rows)
        if total != lock['functions_loopfree']['items'] or not proved:
            raise ValueError('wrong total or no kernel proofs')
        stats = dict(denominator=total, proved=proved, unresolved=total - proved,
                     historical_kernel=sum(r['historical_kernel'] for r in rows), new=sum(r['new'] for r in rows))
        print(split, stats)
        summary['splits'][split] = dict(stats, modules=rows)
    return summary


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('action', choices=['run', 'collect'])
    parser.add_argument('directory', type=Path)
    parser.add_argument('--run', type=int, required=True)
    parser.add_argument('--shard', type=int, choices=range(sum(COUNTS.values())))
    parser.add_argument('--report', type=Path)
    args = parser.parse_args()
    if args.action == 'run':
        if args.shard is None:
            parser.error('run requires --shard')
        if args.shard < COUNTS['dev']:
            run_shard(args.directory, args.run, 'dev', args.shard)
        else:
            run_shard(args.directory, args.run, 'heldout', args.shard - COUNTS['dev'])
    else:
        if not args.report:
            parser.error('collect requires --report')
        stats = collect(args.directory, args.run)
        args.report.write_text(json.dumps(stats, indent=2, sort_keys=True) + '\n')
