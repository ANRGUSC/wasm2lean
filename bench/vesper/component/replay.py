"""Kernel-check Vesper's static component routing from fresh core byte literals."""
import argparse
from contextlib import redirect_stdout
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

from generate import render

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[2]
sys.path.insert(0, str(REPO))
from wasm2lean.lift import blob_lines


def run(root, inputs):
    lib = REPO / 'lean/.lake/build/lib/lean'
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(root), str(lib)]))
    shutil.copyfile(REPO / 'lean/lean-toolchain', root / 'lean-toolchain')
    shutil.copyfile(HERE / 'Route.lean', root / 'Route.lean')
    with (root / 'Component.lean').open('w') as source, redirect_stdout(source):
        render(inputs)

    def lean(*args):
        subprocess.run(['lean', *args], cwd=root, env=env, check=True)

    lean('-o', 'Route.olean', 'Route.lean')
    for i in range(4):
        name = f'Core{i}'
        path = root / name
        path.mkdir()
        # Generate the same file and bytes definitions as split lifting.
        defs = blob_lines((inputs / f'core{i}.wasm').read_bytes())
        (path / 'Blob.lean').write_text('\n'.join([
            'import Wasm2Lean.Slice', 'open Wasm2Lean', 'set_option Elab.async false',
            'set_option maxHeartbeats 0', 'set_option maxRecDepth 1000000',
            f'namespace {name}', *defs, f'end {name}', ''
        ]))
        lean('-o', f'{name}/Blob.olean', f'{name}/Blob.lean')
    lean('Component.lean')
    for name in ('Projection', 'Forced'):
        shutil.copyfile(HERE / f'{name}.lean', root / f'{name}.lean')
        lean('-o', f'{name}.olean', f'{name}.lean')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('inputs', type=Path, help='directory created by extract.py')
    parser.add_argument('--out', type=Path, help='keep generated files in a new directory')
    args = parser.parse_args()
    if args.out:
        args.out.mkdir()
        run(args.out.resolve(), args.inputs)
    else:
        with TemporaryDirectory(prefix='vesper-route-') as tmp:
            run(Path(tmp), args.inputs)


if __name__ == '__main__':
    main()
