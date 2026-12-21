#!/usr/bin/env python3
"""Reconcile 19 archived depth shards and one local development replay.

Place the original GitHub archives in a directory as <artifact_id>.zip, rebuild
s_error with the frozen toolchain, then pass that directory to this script.
It checks receipts and bytes. To repeat the local Lean check, supply a fresh
--replay from the same source revision. No held-out Lean jobs run here.
"""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import tempfile
from zipfile import ZipFile

if __package__:
    from .campaign3_depth_shards import HERE, COUNTS, frozen, groups, shard_name, validate_report
    from .campaign3_frozen import canonical_sha
else:
    from campaign3_depth_shards import HERE, COUNTS, frozen, groups, shard_name, validate_report
    from campaign3_frozen import canonical_sha

EVIDENCE = HERE / 'evidence'
RUN = 50759599214
HOSTED = '8db4d86125e7f97d0d5a96462378ef23fb6d1bb9'
LOCAL = '8959e4286595fc01669bb9afc5bcc2522a6964a9'
REPLAY = EVIDENCE / 'campaign4-s-error-depth.json'
SUMMARY = EVIDENCE / 'campaign4-rust-depth.json'


def receipt(directory, artifact, split, index, replay):
    """Use only the explicitly marked local shard, never substitute on failure."""
    name = shard_name(RUN, split, index)
    programs = groups(split)[index]
    lock, items = frozen(split, programs)
    archive = directory / f"{artifact['artifact_id']}.zip"
    if sha256(archive.read_bytes()).hexdigest() != artifact['archive_sha256']:
        raise ValueError(f'archive digest mismatch for {name}')
    local = split == 'dev' and index == 8
    if local and programs != ['s_error']:
        raise ValueError('unexpected local replay scope')
    with tempfile.TemporaryDirectory() as tmp, ZipFile(archive) as source:
        path = Path(tmp)
        raw = source.read(f'{name}/{name}.json')
        archived = json.loads(raw)
        result = dict(artifact, programs=programs, report_sha256=sha256(raw).hexdigest())
        if local:
            if (archived['commit'] != HOSTED or archived['verified'] != 0
                    or [r['id'] for r in archived['modules'] if 'error' in r] != [m['id'] for _, m in items]):
                raise ValueError('unexpected failed shard')
            raw = replay.read_bytes()
            result.update(local_replay_sha256=sha256(raw).hexdigest())
        if split == 'heldout':
            log = source.read(f'{name}/touch.log')
            (path / 'touch.log').write_bytes(log)
            result['heldout_repeat'] = log.decode().strip()
        for _, module in items:
            wasm = Path(module['wasm']).name
            (path / wasm).write_bytes((HERE / module['wasm']).read_bytes() if local
                                      else source.read(f'{name}/{wasm}'))
        rows = validate_report(json.loads(raw), name, split, LOCAL if local else HOSTED, lock, items, path)
        result.update(verified=sum(len(r['verified']) for r in rows), targets=sum(r['targets'] for r in rows))
        return result, rows


def account(directory, artifacts, replay):
    if [a['shard'] for a in artifacts] != list(range(sum(COUNTS.values()))):
        raise ValueError('missing or duplicated shard')
    shards, splits = [], {}
    for split in COUNTS:
        rows = []
        for i in range(COUNTS[split]):
            item, checked = receipt(directory, artifacts[len(shards)], split, i, replay)
            shards.append(item)
            rows.extend(checked)
        lock, full = frozen(split, None)
        if sorted(r['id'] for r in rows) != sorted(m['id'] for m, _ in full):
            raise ValueError('incomplete or overlapping module set')
        proved = [(r['id'], int(f), d) for r in rows for f, d in r['verified'].items()]
        unresolved = [(r['id'], f) for r in rows for f in r['unresolved']]
        keys = [(m, f, 'loop-free') for m, f in unresolved + [(m, f) for m, f, _ in proved]]
        if canonical_sha(keys) != lock['functions_loopfree']['identity_sha256']:
            raise ValueError('wrong frozen identities')
        splits[split] = dict(modules=len(rows), targets=len(keys), verified=len(proved),
                             unresolved=len(unresolved), new=sum(r['new'] for r in rows),
                             historical_kernel=sum(r['historical_kernel'] for r in rows),
                             verified_budgets_sha256=canonical_sha(proved),
                             unresolved_sha256=canonical_sha(unresolved))
    return dict(splits=splits, shards=shards)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('directory', type=Path)
    parser.add_argument('--replay', type=Path, default=REPLAY)
    args = parser.parse_args()
    expected = json.loads(SUMMARY.read_bytes())
    artifacts = [{k: row[k] for k in ('shard', 'artifact_id', 'archive_sha256')}
                 for row in expected['shards']]
    stats = account(args.directory, artifacts, args.replay)
    if any(stats[key] != expected[key] for key in stats):
        raise SystemExit('archived counts, cohort identities, or evidence digests differ')
    print(json.dumps(stats['splits'], indent=2))
