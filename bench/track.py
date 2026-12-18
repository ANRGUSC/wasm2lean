#!/usr/bin/env python3
"""Benchmark tracks of campaign 2.

A *track* is a corpus with its own frozen split:

  bench/tracks/<track>/            sources (or a deterministic generator) and build.py
  bench/splits/<track>.json        the frozen 80/20 split, with the sha256 of every source
  bench/tracks/<track>/manifest.json   written by the track's build.py

Method (the same for every track): the programs are written first; the split is
decided by a salted hash over the program names before any development on the
track and committed; development uses the dev part only; every evaluation of the
held-out part is appended to bench/results/HELDOUT_TOUCHES.log with its commit.

`freeze` refuses to change an existing split: a program that is not in the file,
or whose source differs from the recorded hash, is an error.
"""
import hashlib, json, os, re

ROOT = os.path.dirname(os.path.abspath(__file__))
SALT = 'wasm2lean-c2-split-v1'


def exports_of(path):
    """`// @export name(kind, ...)` (or `;; @export`) lines of a source file"""
    out = []
    for line in open(path):
        m = re.match(r'\s*(?://|;;|#)\s*@export\s+(\w+)\((.*)\)', line)
        if m:
            kinds = [k.strip() for k in m.group(2).split(',') if k.strip()]
            out.append({'name': m.group(1), 'kinds': kinds})
    return out


def sha256_file(path):
    return hashlib.sha256(open(path, 'rb').read()).hexdigest()


def split_path(track):
    return os.path.join(ROOT, 'splits', track + '.json')


def decide(track, groups, salt=SALT):
    """groups: {stratum: [program, ...]}.  20% of every stratum is held out, by salted hash order."""
    out = {}
    for stratum, progs in sorted(groups.items()):
        ranked = sorted(progs, key=lambda p: hashlib.sha256(('%s:%s:%s:%s' % (salt, track, stratum, p)).encode()).hexdigest())
        k = round(len(ranked) * 0.2)
        for i, p in enumerate(ranked):
            out[p] = 'heldout' if i < k else 'dev'
    return out


def freeze(track, sources, strata=None, note=''):
    """sources: {program: sha256 of its source}.  strata: {program: stratum} (default: one stratum).

    Returns {program: 'dev' | 'heldout'}.  Writes bench/splits/<track>.json the first time and
    verifies against it afterwards."""
    path = split_path(track)
    if os.path.exists(path):
        cur = json.load(open(path))
        for p, h in sources.items():
            e = cur['programs'].get(p)
            if e is None:
                raise SystemExit('track %s: program %s is not in the frozen split %s' % (track, p, path))
            if e['sha256'] != h:
                raise SystemExit('track %s: source of %s changed since the split was frozen' % (track, p))
        return {p: cur['programs'][p]['split'] for p in sources}
    groups = {}
    for p in sources:
        groups.setdefault((strata or {}).get(p, 'all'), []).append(p)
    sp = decide(track, groups)
    doc = {'track': track, 'salt': SALT,
           'rule': '20% of every stratum held out: programs ranked by sha256("<salt>:<track>:<stratum>:<program>"), '
                   'the first round(0.2 n) are held out',
           'note': note,
           'programs': {p: {'split': sp[p], 'sha256': sources[p], 'stratum': (strata or {}).get(p, 'all')}
                        for p in sorted(sources)}}
    os.makedirs(os.path.dirname(path), exist_ok=True)
    json.dump(doc, open(path, 'w'), indent=1, sort_keys=True)
    return sp


def manifest_path(track):
    return os.path.join(ROOT, 'tracks', track, 'manifest.json')


def write_manifest(track, modules, extra=None):
    doc = {'track': track, 'modules': modules}
    doc.update(extra or {})
    json.dump(doc, open(manifest_path(track), 'w'), indent=1)
    by = {}
    for m in modules:
        by.setdefault((m['split'], m['family']), []).append(m)
    for k in sorted(by):
        print('%-8s %-8s modules=%d programs=%d exports=%d' % (
            k[0], k[1], len(by[k]), len(set(m['prog'] for m in by[k])), sum(len(m['exports']) for m in by[k])))
    print('track %s: %d modules' % (track, len(modules)))
