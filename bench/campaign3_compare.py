#!/usr/bin/env python3
"""Compare one complete repeated campaign cohort without dropping hard items."""
import argparse
from collections import Counter
import json
from pathlib import Path

if __package__:
    from .campaign3_frozen import INPUTS, ROOT
else:
    from campaign3_frozen import INPUTS, ROOT

ASSUMPTIONS = ('hyps', 'named', 'data', 'tied', 'tied_sp')


def comparison_status(verdict):
    """Do not count a residual formula as either a proof or a refutation."""
    raw = verdict.get('status')
    if raw in ('refuted', 'counterexample'):
        return raw
    if raw != 'proved':
        return 'open:' + str(raw or 'missing')
    axioms = verdict.get('axioms') or []
    proof = ('kernel' if verdict.get('kernel_only') else
             'native' if any('native' in ax for ax in axioms) else 'unclassified')
    scope = 'conditional' if any(verdict.get(k) for k in ASSUMPTIONS) else 'proved'
    return scope + ':' + proof


def rows(report):
    pairs, modules = {}, {}
    for task in report['pairs']:
        if task.get('error'):
            raise ValueError(f"pair job reports an error: {task['a']} / {task['b']}: {task['error']}")
        for item in task['pairs']:
            key = (task['a'], task['b'], item['label'], item['kind'])
            if key in pairs:
                raise ValueError(f'duplicate comparison: {key}')
            pairs[key] = item
    for m in report['modules']:
        for index, item in m['functions'].items():
            key = (m['id'], int(index), item['kind'])
            if key in modules:
                raise ValueError(f'duplicate function: {key}')
            modules[key] = item if m['certified'] else {'uncertified': True}
    return pairs, modules


def same_keys(kind, base, candidate):
    missing = sorted(base.keys() - candidate.keys())
    new = sorted(candidate.keys() - base.keys())
    if missing or new:
        raise ValueError(f'{kind} identity drift: {len(missing)} missing, {len(new)} new; '
                         f'first missing {missing[:3]!r}; first new {new[:3]!r}')


def compare(baseline, rerun):
    base, base_f = rows(baseline)
    current, current_f = rows(rerun)
    same_keys('comparison', base, current)
    same_keys('function', base_f, current_f)
    report = {}
    for kind in ('loop-free', 'looping'):
        keys = [k for k in base if k[-1] == kind]
        for name, field in (('observation', None), ('whole_state', 'state')):
            before = {k: comparison_status(base[k].get(field, {}) if field else base[k]) for k in keys}
            after = {k: comparison_status(current[k].get(field, {}) if field else current[k]) for k in keys}
            report[f'{kind}/{name}'] = {
                'denominator': len(keys),
                'before': dict(Counter(before.values())),
                'after': dict(Counter(after.values())),
                'changes': [dict(pair=k, before=before[k], after=after[k])
                            for k in sorted(keys) if before[k] != after[k]],
            }
    def prop_counts(functions):
        f = [record for (_, _, kind), record in functions.items() if kind == 'loop-free']
        counters = {'eligible': len(f), 'uncertified_functions': sum(bool(x.get('uncertified')) for x in f),
                    'summary_derived': sum(bool(x.get('tree')) for x in f)}
        for field in ('no_trap', 'terminates', 'memory_safety', 'frame_proof'):
            counters[field] = dict(Counter(comparison_status(v.get(field, {})) for v in f))
        return counters
    report['loop-free/property'] = {'before': prop_counts(base_f), 'after': prop_counts(current_f)}
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('cohort', choices=INPUTS)
    parser.add_argument('report', type=Path)
    opts = parser.parse_args()
    baseline = json.loads((ROOT / INPUTS[opts.cohort] / 'results.json').read_bytes())
    rerun = json.loads(opts.report.read_bytes())
    try:
        result = compare(baseline, rerun)
    except ValueError as error:
        parser.exit(1, str(error) + '\n')
    print(json.dumps({'cohort': opts.cohort, 'commit': rerun.get('commit'), 'verdicts': result},
                     sort_keys=True, indent=2))


if __name__ == '__main__':
    main()
