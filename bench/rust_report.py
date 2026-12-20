#!/usr/bin/env python3
"""Audit the collected Rust JSON and reproduce the by-build tables of section H."""
import argparse
from collections import Counter, defaultdict
import hashlib
import json
from pathlib import Path

BENCH = Path(__file__).resolve().parent
KERNEL = {'propext', 'Classical.choice', 'Quot.sound'}
NATIVE = {'bv_decide (native)', 'Lean.ofReduceBool', 'Lean.trustCompiler'}


def validate(verdict):
    """Every counted proof must include its own axiom classification."""
    if verdict.get('status') not in ('proved', 'conditional', 'residual'):
        return
    axioms = set(verdict['axioms'])
    if not axioms <= KERNEL | NATIVE or verdict['kernel_only'] != (axioms <= KERNEL):
        raise ValueError(f"inconsistent axiom report: {verdict}")


def summary(split, verify, name=None):
    folder = BENCH / 'results' / (name or 'c2-H-rust-props-' + split)
    run = json.loads((folder / 'results.json').read_text())
    manifest = json.loads((BENCH / 'tracks/rust/manifest.json').read_text())['modules']
    paths = {m['id']: BENCH / m['wasm'] for m in manifest if m['split'] == split}
    hashes = {k: v for s in run['shards'] for k, v in s['sha256'].items()}
    if set(paths) != set(hashes) or set(paths) != {m['id'] for m in run['modules']}:
        raise ValueError('module or digest missing')
    if verify:
        for name, path in paths.items():
            if hashlib.sha256(path.read_bytes()).hexdigest() != hashes[name]:
                raise ValueError(f'binary differs: {name}')
    fs = [f for m in run['modules'] for f in m['functions'].values()]
    for f in fs:
        if f['attempted']:
            validate(f['no_trap'])
            validate(f['terminates'])
        if f.get('loop', {}).get('attempted'):
            validate(f['loop']['no_trap'])

    by_build = defaultdict(Counter)
    for pair in run['pairs']:
        c = by_build[pair['cfg']]
        for e in pair['pairs']:
            validate(e)
            validate(e.get('state', {}))
            c['all'] += 1
            if e['kind'] == 'looping':
                if e['status'] != 'not attempted':
                    raise ValueError('update the loop-equivalence report')
                continue
            c['lf'] += 1
            if e['status'] == 'proved':
                c['kernel' if e['kernel_only'] else 'bv'] += 1
                c['data'] += any(k.startswith('hdat') for k in e['named'])
            else:
                c[e['status']] += 1
            state = e.get('state', {})
            if state.get('status') == 'proved':
                c['state' if state['kernel_only'] else 'state_bv'] += 1
    total = sum(by_build.values(), Counter())
    expected = (145, 10841, 290, 1990) if split == 'dev' else (35, 2179, 70, 460)
    actual = (len(run['modules']), len(fs), len(run['pairs']), total['all'])
    if actual != expected:
        raise ValueError(f'incomplete {split}: {actual}, expected {expected}')
    print('| Builds | All | Loop-free | Kernel | BV | Data | Open | Failed | Skipped | State kernel | State BV |')
    print('|---|' + '---:|' * 10)
    keys = ['all', 'lf', 'kernel', 'bv', 'data', 'residual', 'failed', 'not attempted', 'state', 'state_bv']
    for label, c in sorted(by_build.items()) + [('Total', total)]:
        if c['lf'] != sum(c[x] for x in ['kernel', 'bv', 'residual', 'failed', 'not attempted']):
            raise ValueError(f'unknown status for {label}')
        print('| ' + label + ' | ' + ' | '.join(f'{c[k]:,}' for k in keys) + ' |')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('split', choices=['dev', 'heldout'])
    parser.add_argument('--verify-binaries', action='store_true')
    parser.add_argument('--name', help='run name passed to rust_shards.py')
    a = parser.parse_args()
    summary(a.split, a.verify_binaries, a.name)
