#!/usr/bin/env python3
"""Classify each frozen looping comparison using recorded per-build shapes."""
from collections import Counter, defaultdict
import json

if __package__:
    from .campaign3_frozen import COUNTS, INPUTS, ROOT
else:
    from campaign3_frozen import COUNTS, INPUTS, ROOT


def profile(matches):
    if not matches:
        return 'absent'
    if len(matches) > 1:
        return 'ambiguous'
    item, = matches
    if item['kind'] == 'loop-free':
        return 'loop-free'
    loop = item.get('loop')
    if loop is None:
        return 'transitively looping'
    if loop.get('attempted'):
        return 'simple loop safety attempted'
    return loop.get('why') or 'other loop'


def inventory(cohort):
    report = json.loads((ROOT / INPUTS[cohort] / 'results.json').read_text())
    exports = defaultdict(list)
    for module in report['modules']:
        for item in module['functions'].values():
            exports[module['id'], item.get('name')].append(item)
    counts = Counter()
    examples = defaultdict(list)
    for pair in report['pairs']:
        for r in pair['pairs']:
            if r['kind'] != 'looping':
                continue
            a, b, label = pair['a'], pair['b'], r['label']
            family = ' | '.join(sorted([profile(exports[a, label]), profile(exports[b, label])]))
            counts[family] += 1
            if len(examples[family]) < 3:
                examples[family].append([a, b, label])
    denominator = COUNTS[cohort][1]
    if sum(counts.values()) != denominator:
        raise ValueError(f'{cohort}: incomplete inventory')
    return {family: {'count': counts[family], 'examples': examples[family]} for family in sorted(counts)}


if __name__ == '__main__':
    print(json.dumps({key: inventory(key) for key in INPUTS}, indent=2, sort_keys=True))
