"""Audit the six existing state-only s_num comparisons in a later rerun."""
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from wasm2lean.prove import STD  # noqa: E402

ROOT = Path(__file__).resolve().parent / 'results'
BASE = ROOT / 'c2-H-rust-props-heldout/results.json'


def items(doc):
    result = {}
    for pair in doc['pairs']:
        if pair['prog'] != 's_num':
            continue
        for verdict in pair['pairs']:
            key = (pair['a'], pair['b'], verdict['label'])
            if key in result:
                raise SystemExit(f'duplicate Rust comparison {key}')
            result[key] = verdict
    return result


def unconditional(row):
    return (row['status'] == 'proved' and not row['extra_assumptions']
            and bool(row['theorem']) and row['kernel_only'] is True
            and isinstance(row['axioms'], list) and set(row['axioms']) <= STD)


def main():
    before = items(json.loads(BASE.read_text()))
    after_doc = json.loads(Path(sys.argv[1]).read_text())
    after = items(after_doc)
    if set(after) != set(before):
        raise SystemExit('candidate Rust comparison identities differ from the frozen s_num slice')
    target = {key for key, v in before.items()
              if v['kind'] == 'loop-free' and v['status'] != 'proved' and v['state']['status'] == 'proved'}
    if len(target) != 6:
        raise SystemExit('unexpected state-only comparator count')
    out = []
    fields = ('hyps', 'named', 'data', 'tied', 'tied_sp')

    def evidence(verdict):
        return dict(status=verdict['status'], derivation=verdict.get('derivation'),
                    theorem=verdict.get('theorem'), axioms=verdict.get('axioms'),
                    kernel_only=verdict.get('kernel_only'),
                    extra_assumptions={k: verdict[k] for k in fields if verdict.get(k)})

    for key in sorted(target):
        v = after[key]
        row = dict(a=key[0], b=key[1], export=key[2], **evidence(v))
        if 'projection' in v:
            row['conditional_projection'] = evidence(v['projection'])
        out.append(row)
    closed = sum(unconditional(x) for x in out)
    conditional = sum(not unconditional(x) and x.get('conditional_projection', {}).get('status') == 'proved'
                      and bool(x['conditional_projection']['extra_assumptions']) for x in out)
    print(f's_num: {closed}/{len(target)} kernel proofs without extra assumptions, '
          f'{conditional} conditional only', file=sys.stderr)
    print(json.dumps({'candidate': after_doc['commit'], 'slice': 's_num repeated held-out cases',
                      'baseline_proved_on_slice_targets': 0, 'targets': len(target),
                      'proved_without_added_assumptions': closed,
                      'proved_only_with_added_assumptions': conditional, 'rows': out}, indent=2))
    sys.exit(0 if closed == len(target) else 1)


if __name__ == '__main__':
    main()
