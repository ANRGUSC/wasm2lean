#!/usr/bin/env python3
"""Measure conditional dispatch bounds on a frozen Rust split.

Rebuild with bench/tracks/rust/build.py first. Each selected program includes
all five configurations. Planning emits no proof counts. The original direct
certificates and their frozen fuel budgets must be unchanged.
"""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import time

if __package__:
    from .campaign3_depth_shards import COUNTS, HERE, depth, frozen, groups
else:
    from campaign3_depth_shards import COUNTS, HERE, depth, frozen, groups


def proposal(baseline, module, data):
    if len(data) != module['bytes'] or sha256(data).hexdigest() != module['sha256']:
        raise ValueError(f"changed binary for {module['id']}")
    name = 'Managed_' + module['prog'] + '_' + module['cfg'].replace('-', '_')
    ml = depth.DepthLifter(data, name, managed_table=True)
    direct = depth.plan(ml.m)
    targets = {int(f): v for f, v in baseline['functions'].items() if v['kind'] == 'loop-free'}
    if direct != {f: c for f, c in ml.candidates.items() if not c.managed}:
        raise ValueError('direct plan changed')
    if not set(ml.candidates) <= set(targets):
        raise ValueError('function scope changed')
    if any(targets[f]['attempted'] and targets[f]['fuel'] != c.depth for f, c in direct.items()):
        raise ValueError('direct fuel changed')
    row = dict(id=module['id'], sha256=module['sha256'], targets=len(targets),
               direct=len(direct), managed=len(ml.candidates) - len(direct),
               unresolved=sorted(set(targets) - ml.candidates.keys()))
    return row, ml, targets, direct


def measure(baseline, module, plan_only):
    row, ml, targets, direct = proposal(baseline, module, (HERE / module['wasm']).read_bytes())
    if not plan_only:
        with tempfile.TemporaryDirectory() as directory:
            checked, proofs = depth.check(ml, targets, directory)
        if proofs.keys() != ml.candidates.keys() or not checked['ok'] or not depth.C.audit_clean(checked['audit']):
            raise ValueError('incomplete proof or audit for ' + ml.name + '\n' + checked['out'][-1200:])
        for f, verdict in proofs.items():
            status = 'proved' if f in direct else 'conditional'
            hyps = [] if f in direct else ['Wasm2Lean.CallDepth.ManagedTable host']
            if verdict['status'] != status or verdict['hyps'] != hyps or verdict['fuel'] != ml.candidates[f].depth:
                raise ValueError('changed premises')
        row.update(audit=checked['audit'], namespace=ml.name,
                   conditional_budgets={str(f): v['fuel'] for f, v in proofs.items() if f not in direct})
    return row


def revision():
    if subprocess.check_output(['git', 'status', '--porcelain', '--', 'lean', 'wasm2lean', 'bench/*.py'],
                               cwd=HERE.parent):
        raise ValueError('commit Lean, generator, and measurement changes before evaluation')
    return subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=HERE, text=True).strip()


def report(commit, split, lock, plan_only, rows):
    files = ['bench/campaign4_managed_depth.py', 'lean/Wasm2Lean/CallDepth.lean',
             'wasm2lean/check.py', 'wasm2lean/depth.py', 'wasm2lean/lift.py']
    hashes = {f: sha256((HERE.parent / f).read_bytes()).hexdigest() for f in files}
    return dict(mode='planning-only' if plan_only else 'kernel-checked', split=split, commit=commit,
                source=lock['report_sha256'], source_files=hashes,
                property='invoke excludes .oof from the guest budget onward. Traps remain possible.',
                managed_requires='A host-managed table whose dispatch never returns .oof',
                targets=sum(r['targets'] for r in rows), direct=sum(r['direct'] for r in rows),
                managed=sum(r['managed'] for r in rows), modules=rows)


def run(programs, split, plan_only, path, build=False, archive=False):
    commit = revision()
    lock, items = frozen(split, programs)
    if build:
        subprocess.run([sys.executable, HERE / 'tracks/rust/build.py', '--programs', *programs], check=True)
    if split == 'heldout':
        mode = 'plan' if plan_only else 'kernel'
        event = (f'{time.strftime("%Y-%m-%d %H:%M:%S")} run={path.stem} commit={commit} dirty=no '
                 f'modules={len(items)} track=rust kind=managed-depth-{mode}\n')
        with (HERE / 'results/HELDOUT_TOUCHES.log').open('a') as log:
            log.write(event)
        if archive:
            (path.parent / 'touch.log').write_text(event)
    rows = []
    for base, module in items:
        row = measure(base, module, plan_only)
        print(row['id'], row['direct'], row['managed'], '/', row['targets'], flush=True)
        rows.append(row)
        if archive:
            shutil.copyfile(HERE / module['wasm'], path.parent / Path(module['wasm']).name)
    return report(commit, split, lock, plan_only, rows)


def validate(row, base, module, data):
    expected, ml, _, _ = proposal(base, module, data)
    budgets = {str(f): c.depth for f, c in ml.candidates.items() if c.managed}
    expected.update(namespace=ml.name, conditional_budgets=budgets, audit=row.get('audit'))
    if (row != expected or any(type(v) is not int for v in row['conditional_budgets'].values())
            or not depth.C.audit_clean(row.get('audit'))
            or row['audit']['theorems'] < 1 + len(ml.candidates)):
        raise ValueError('incomplete or tainted managed depth receipt')


def collect(directory):
    commit = revision()
    result = {}
    shard = 0
    for split in COUNTS:
        checked = []
        for programs in groups(split):
            lock, items = frozen(split, programs)
            name = f'managed-{shard}'
            root = directory / name
            data = json.loads((root / (name + '.json')).read_bytes())
            rows = data['modules']
            if data != report(commit, split, lock, False, rows) or len(rows) != len(items):
                raise ValueError(f'mixed, partial or planning-only receipt in {name}')
            for row, (base, module) in zip(rows, items):
                validate(row, base, module, (root / Path(module['wasm']).name).read_bytes())
            if split == 'heldout':
                log = (root / 'touch.log').read_text().splitlines()
                suffix = (f' run={name} commit={commit} dirty=no modules={len(rows)} '
                          'track=rust kind=managed-depth-kernel')
                if len(log) != 1 or not log[0].endswith(suffix):
                    raise ValueError('missing held-out repeat provenance')
            checked.extend(rows)
            shard += 1
        lock, full = frozen(split, None)
        result[split] = report(commit, split, lock, False, checked)
        if (sorted(r['id'] for r in checked) != sorted(m['id'] for m, _ in full)
                or result[split]['targets'] != lock['functions_loopfree']['items']):
            raise ValueError('cohort mismatch')
    if {p.name for p in directory.iterdir()} != {f'managed-{n}' for n in range(shard)}:
        raise ValueError('unexpected receipt directory')
    return result


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--split', choices=list(COUNTS), default='dev')
    parser.add_argument('--plan-only', action='store_true')
    parser.add_argument('--report', type=Path, required=True)
    selection = parser.add_mutually_exclusive_group()
    selection.add_argument('--programs', nargs='+')
    selection.add_argument('--shard', type=int, choices=range(sum(COUNTS.values())))
    selection.add_argument('--collect', type=Path)
    args = parser.parse_args()
    if (args.shard is not None or args.collect) and (args.plan_only or args.split != 'dev'):
        parser.error('sharded execution always uses the two frozen splits and kernel checking')
    if args.collect:
        result = collect(args.collect)
    elif args.shard is not None:
        split = 'dev' if args.shard < COUNTS['dev'] else 'heldout'
        index = args.shard if split == 'dev' else args.shard - COUNTS['dev']
        name = f'managed-{args.shard}'
        args.report = args.report / name / (name + '.json')
        args.report.parent.mkdir(parents=True)
        result = run(groups(split)[index], split, False, args.report, build=True, archive=True)
    else:
        result = run(args.programs, args.split, args.plan_only, args.report)
    args.report.write_text(json.dumps(result, indent=2, sort_keys=True) + '\n')
