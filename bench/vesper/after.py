"""Replay retained raw calls against checkBytes and the verified post-validator."""
import argparse
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[1]


def replay(records, source, linked):
    if not records:
        raise ValueError('No records')
    paths = [linked, source / '.lake/build/lib/lean', REPO / 'lean/.lake/build/lib/lean']
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(str(p.resolve()) for p in paths))
    with TemporaryDirectory() as tmp:
        for i, r in enumerate(records):
            if r['case'] != i or type(r['accepted']) is not bool:
                raise ValueError('Invalid transcript')
            (Path(tmp) / f'{i}.json').write_bytes(r['manifest'].encode())
            for name, ext in [('receipt', 'bin'), ('pins', 'pins')]:
                (Path(tmp) / f'{i}.{ext}').write_bytes(bytes.fromhex(r[name]))
        env.update(VESPER_INPUTS=tmp, VESPER_COUNT=str(len(records)))
        proc = subprocess.run(['lean', str(HERE / 'After.lean')], env=env,
                              stdout=subprocess.PIPE, text=True)
        if proc.returncode:
            raise RuntimeError(proc.stdout[:1000])
    lines = proc.stdout.splitlines()
    if len(lines) != len(records):
        raise ValueError('Missing or extra verdicts')
    counts = [0, 0]
    for i, (r, line) in enumerate(zip(records, lines)):
        tag, original, independent = map(int, line.split())
        expected = int(r['accepted'])
        # This corpus contains exactly one pinned success. The post-validator
        # refuses source axioms, even if the supplied pin matches.
        allowed = not r['pins'] and not json.loads(r['manifest'])['sourceAxioms']
        if (tag, original, independent) != (i, expected, int(expected and allowed)):
            raise ValueError(f'Unexpected replay at case {i}: {line}')
        counts[0] += original
        counts[1] += independent
    print(json.dumps(dict(calls=len(records), checkBytes=counts[0], post=counts[1])))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('inputs', type=Path)
    parser.add_argument('source', type=Path)
    parser.add_argument('linked', type=Path)
    args = parser.parse_args()
    replay(json.loads(args.inputs.read_text()), args.source, args.linked)
