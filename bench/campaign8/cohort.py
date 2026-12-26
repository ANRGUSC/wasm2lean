"""The rows of each cohort: `dev`, `heldout` (the old held-out split) and `holdout8` (the new set).

For the first two the frozen reports name the rows. For the new set `holdout8/pins.json` does:
every pair of builds of a program, for every exported function that all builds share. Both ways give the hashes of
the binaries, and nothing here opens a binary.
"""
import itertools
import json
from pathlib import Path

BENCH = Path(__file__).resolve().parents[1]
REPORTS = {'orig': 'full-50593723134-props-%s', 'rust': 'c2-H-rust-props-%s'}
MANIFESTS = {'orig': 'manifest.json', 'rust': 'tracks/rust/manifest.json'}
COHORTS = ('dev', 'heldout', 'holdout8')
PINS, BUILDS = BENCH / 'holdout8' / 'pins.json', BENCH / 'build' / 'holdout8'


def pinned(source, pins=None, builds=None):
    """the rows of a set that a pin file describes"""
    rows, digests, paths = [], {}, {}
    family = {'orig': 'c/', 'rust': 'rust/'}[source]
    for p in json.loads(Path(pins or PINS).read_text())['programs']:
        if not p['program'].startswith(family):
            continue
        for cfg, digest in p['wasm'].items():
            key = '%s/%s' % (p['program'], cfg)
            digests[key] = digest
            paths[key] = Path(builds or BUILDS) / ('%s__%s.wasm' % (p['program'], cfg))
        for a, b in itertools.combinations(sorted(p['wasm']), 2):
            for label in p['exports']:
                rows.append(('%s/%s' % (p['program'], a), '%s/%s' % (p['program'], b), label,
                             'looping' if label in p['looping'] else 'loop-free', None))
    return rows, digests, paths


def load(source, cohort, pins=None, builds=None):
    """rows (a, b, label, kind, status in the frozen report), hashes and paths of the binaries"""
    if cohort == 'holdout8':
        rows, digests, paths = pinned(source, pins, builds)
    else:
        report = json.loads((BENCH / 'results' / (REPORTS[source] % cohort) / 'results.json').read_text())
        digests = {k: v for s in report.get('shards', []) if isinstance(s, dict) for k, v in s.get('sha256', {}).items()}
        paths = {x['id']: BENCH / x['wasm'] for x in json.loads((BENCH / MANIFESTS[source]).read_text())['modules']
                 if x['split'] == cohort}
        rows = [(t['a'], t['b'], p['label'], p['kind'], p.get('status')) for t in report['pairs'] for p in t['pairs']]
    keep = [r for r in rows if source == 'rust' or r[3] == 'looping']
    if len({r[:3] for r in keep}) != len(keep):
        raise SystemExit('repeated row in the cohort')
    return keep, digests, paths
