"""Audit the six existing state-only s_num comparisons in a later rerun."""
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent / 'results'
BASE = ROOT / 'c2-H-rust-props-heldout/results.json'


def items(doc):
    return {(p['a'], p['b'], v['label']): v
            for p in doc['pairs'] for v in p['pairs'] if p['prog'] == 's_num'}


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
    for key in sorted(target):
        v = after[key]
        out.append(dict(a=key[0], b=key[1], export=key[2], status=v['status'],
                        derivation=v.get('derivation'), theorem=v.get('theorem'),
                        axioms=v.get('axioms'), extra_assumptions={k: v[k] for k in
                            ('hyps', 'named', 'data', 'tied', 'tied_sp') if v.get(k)}))
    closed = sum(x['status'] == 'proved' and not x['extra_assumptions'] for x in out)
    print(json.dumps({'candidate': after_doc['commit'], 'slice': 's_num repeated held-out cases',
                      'baseline_proved_on_slice_targets': 0, 'targets': len(target),
                      'proved_without_added_assumptions': closed, 'rows': out}, indent=2))
    sys.exit(0 if closed == len(target) else 1)


if __name__ == '__main__':
    main()
