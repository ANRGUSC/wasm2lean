#!/usr/bin/env python3
"""Check structural fuel bounds on a reproducible slice of the frozen Rust cohort.

Rebuild first: python3 bench/tracks/rust/build.py --programs n_assert n_iter
Then: python3 bench/campaign3_rust_depth.py --programs n_assert n_iter --report bounds.json

The historical loop-free set defines the denominator, including indirect calls.
Report every unresolved index, even if a module check fails. The optional program
filter always includes all five configurations. Keep held-out runs separate.
"""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
import time
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from bench.campaign3_frozen import INPUTS, ROOT, one
from bench.campaign3_rust_obligations import classify
from wasm2lean import depth


def frozen(split, programs):
    cohort = 'rust-' + split
    lock = json.loads((HERE / 'campaign3_frozen.json').read_text())[cohort]
    if one(cohort) != lock:
        raise ValueError('frozen cohort or report drift')
    baseline = json.loads((ROOT / INPUTS[cohort] / 'results.json').read_bytes())
    digests = {k: v for shard in baseline['shards'] for k, v in shard['sha256'].items()}
    items = [m for m in baseline['modules'] if not programs or m['prog'] in programs]
    if programs and {m['prog'] for m in items} != set(programs):
        raise ValueError('unknown program or wrong split')
    manifest = json.loads((HERE / 'tracks/rust/manifest.json').read_text())['modules']
    modules = {m['id']: m for m in manifest if m['split'] == split and (not programs or m['prog'] in programs)}
    if len(items) != len(modules) or {m['id'] for m in items} != set(modules):
        raise ValueError('module identity drift')
    return lock, [(m, dict(modules[m['id']], sha256=digests[m['id']])) for m in items]


def evaluate(baseline, module, directory, timeout):
    targets = {int(f): v for f, v in baseline['functions'].items() if v['kind'] == 'loop-free'}
    original = {f for f, v in targets.items() if baseline['certified']
                and classify(v.get('terminates', {})) == 'proved:kernel'}
    row = dict(id=module['id'], targets=len(targets), historical_kernel=len(original),
               verified={}, unresolved=sorted(targets), new=0)
    try:
        data = (HERE / module['wasm']).read_bytes()
        if len(data) != module['bytes'] or sha256(data).hexdigest() != module['sha256']:
            raise ValueError('binary differs from frozen digest')
        ml = depth.DepthLifter(data, 'Depth_' + module['prog'] + '_' + module['cfg'].replace('-', '_'))
        row['sha256'] = sha256(data).hexdigest()
        if set(map(int, baseline['functions'])) != set(range(ml.m.n_imported_funcs,
                                                           ml.m.n_imported_funcs + len(ml.m.funcs))):
            raise ValueError('function identity drift')
        if set(ml.candidates) - set(targets):
            raise ValueError('unexpected non-loop-free candidate')
        if any(v['attempted'] and f in ml.candidates and v['fuel'] != ml.candidates[f].depth
               for f, v in targets.items()):
            raise ValueError('historical fuel drift')
        checked, proofs = depth.check(ml, targets, directory, timeout=timeout)
        row['audit'] = checked['audit']
        if not checked['ok'] or len(proofs) != len(ml.candidates):
            raise ValueError('Lean check or audit failed: ' + checked['out'][-1200:])
        row.update(verified={str(f): v['fuel'] for f, v in sorted(proofs.items())},
                   unresolved=sorted(set(targets) - proofs.keys()), new=len(set(proofs) - original))
    except (OSError, ValueError, RuntimeError) as exc:
        row['error'] = str(exc)
    return row


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--programs', nargs='+')
    p.add_argument('--split', choices=['dev', 'heldout'], default='dev')
    p.add_argument('--report', type=Path, required=True)
    p.add_argument('--timeout', type=int, default=1800)
    p.add_argument('--require-all', action='store_true')
    opts = p.parse_args()
    lock, items = frozen(opts.split, opts.programs)
    commit = subprocess.check_output(['git', 'rev-parse', 'HEAD'], text=True, cwd=HERE).strip()
    dirty = bool(subprocess.check_output(['git', 'status', '--porcelain', '--', 'lean', 'wasm2lean',
                                         'bench/campaign3_rust_depth.py'], cwd=HERE.parent))
    rows = []
    if opts.split == 'heldout':
        with (ROOT / 'HELDOUT_TOUCHES.log').open('a') as log:
            print(time.strftime('%Y-%m-%d %H:%M:%S'), f'run={opts.report.stem} commit={commit}',
                  'dirty=' + ('yes' if dirty else 'no'), f'modules={len(items)} track=rust kind=depth-repeat', file=log)
    report = dict(split=opts.split, source=lock['report_sha256'], commit=commit, dirty=dirty,
                  property='invoke ≠ .oof at every fuel ≥ indicated depth',
                  denominator=sum(v['kind'] == 'loop-free' for m, _ in items for v in m['functions'].values()),
                  modules=rows)
    for m, module in items:
        with tempfile.TemporaryDirectory() as d:
            row = evaluate(m, module, d, opts.timeout)
        rows.append(row)
        print(row['id'], len(row['verified']), '/', row['targets'], row.get('error', ''), flush=True)
        report.update(verified=sum(len(r['verified']) for r in rows), new=sum(r['new'] for r in rows),
                      complete=len(rows) == len(items))
        opts.report.write_text(json.dumps(report, indent=2, sort_keys=True) + '\n')
    print('Verified', report['verified'], 'of', report['denominator'], 'new', report['new'])
    if any('error' in row for row in rows) or (opts.require_all and report['verified'] != report['denominator']):
        raise SystemExit(1)


if __name__ == '__main__':
    main()
