#!/usr/bin/env python3
"""Verify Campaign 3's frozen cohorts from immutable Campaign 2 reports."""
import hashlib
import json
from pathlib import Path
from collections import Counter

ROOT = Path(__file__).resolve().parent / 'results'
INPUTS = {
    'original-dev': 'full-50593723134-props-dev',
    'original-heldout': 'full-50593723134-props-heldout',
    'rust-dev': 'c2-H-rust-props-dev',
    'rust-heldout': 'c2-H-rust-props-heldout',
}
COUNTS = {
    'original-dev': (1060, 1370, 623),
    'original-heldout': (141, 350, 85),
    'rust-dev': (536, 1454, 3341),
    'rust-heldout': (141, 319, 730),
}


def canonical_sha(entries):
    txt = json.dumps(sorted(entries), separators=(',', ':'), ensure_ascii=True)
    return hashlib.sha256(txt.encode('utf-8')).hexdigest()


def one(name):
    raw = (ROOT / INPUTS[name] / 'results.json').read_bytes()
    report = json.loads(raw)
    pairs, functions = [], []
    observations, whole_state = Counter(), Counter()
    for task in report['pairs']:
        for item in task['pairs']:
            kind = item['kind']
            pairs.append((task['a'], task['b'], item['label'], kind))
            observations[(kind, item['status'])] += 1
            whole_state[(kind, item.get('state', {}).get('status', 'unreported'))] += 1
    for module in report['modules']:
        for index, record in module['functions'].items():
            functions.append((module['id'], int(index), record['kind']))

    def freeze(entries):
        if len(entries) != len(set(entries)):
            raise ValueError(f'{name}: duplicate frozen identities')
        return {'items': len(entries), 'identity_sha256': canonical_sha(entries)}

    loop_free = [p for p in pairs if p[-1] == 'loop-free']
    looping = [p for p in pairs if p[-1] == 'looping']
    property_items = [f for f in functions if f[-1] == 'loop-free']
    got = tuple(map(len, (loop_free, looping, property_items)))
    if got != COUNTS[name] or len(pairs) != len(loop_free) + len(looping):
        raise ValueError(f'{name}: expected {COUNTS[name]}, got {got}')
    return {
        'source': f'bench/results/{INPUTS[name]}/results.json',
        'report_sha256': hashlib.sha256(raw).hexdigest(),
        'pairs_loopfree': freeze(loop_free),
        'pairs_looping': freeze(looping),
        'functions_loopfree': freeze(property_items),
        'baseline_observations': {f'{k[0]}:{k[1]}': v for k, v in sorted(observations.items())},
        'baseline_whole_state': {f'{k[0]}:{k[1]}': v for k, v in sorted(whole_state.items())},
    }


if __name__ == '__main__':
    print(json.dumps({key: one(key) for key in INPUTS}, indent=2, sort_keys=True))
