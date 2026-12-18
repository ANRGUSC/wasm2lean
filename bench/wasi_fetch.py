#!/usr/bin/env python3
"""Fetch the out-of-distribution set of the WASI track: the official WASI test suite.

  python3 -I bench/wasi_fetch.py [DEST]          default DEST: bench/build/ood-wasi

https://github.com/WebAssembly/wasi-testsuite, branch `prod/testsuite-base` (the
branch with the prebuilt binaries), pinned to the commit below.  The programs were
written and compiled by the WASI subgroup (AssemblyScript, C with wasi-sdk, Rust);
nothing here was written or compiled for this project.  Only the `wasm32-wasip1`
tests are taken (the `wasm32-wasip3` ones are components).

Every test `NAME.wasm` may have a specification `NAME.json` with `args`, `env`, a
directory `root` to preopen as `/`, and the expected `exit_code` / `stdout`.  DEST gets

    <language>__NAME.wasm
    <language>__NAME.cases.json      one case in the format of bench/wasi.py:
                                     args, env, "root" (a directory copied for each run), "expect"
    roots/<language>/...             the fixture directories

Nothing fetched is committed (bench/build/ is ignored); files are copied, never executed.
"""
import json, os, shutil, subprocess, sys

REPO = 'https://github.com/WebAssembly/wasi-testsuite'
BRANCH = 'prod/testsuite-base'
COMMIT = 'de056c60895ff589996da758c91200cda41feebe'
HERE = os.path.dirname(os.path.abspath(__file__))


def main():
    dest = os.path.abspath(sys.argv[1]) if len(sys.argv) > 1 else os.path.join(HERE, 'build', 'ood-wasi')
    src = os.path.join(dest, '.src')
    if not os.path.isdir(os.path.join(src, '.git')):
        os.makedirs(dest, exist_ok=True)
        subprocess.run(['git', 'init', '-q', src], check=True)
        subprocess.run(['git', '-C', src, 'remote', 'add', 'origin', REPO], check=True)
    subprocess.run(['git', '-C', src, 'fetch', '-q', '--depth', '1', 'origin', COMMIT], check=True)
    subprocess.run(['git', '-C', src, 'checkout', '-q', '--detach', COMMIT], check=True)
    n = 0
    for lang in ('assemblyscript', 'c', 'rust'):
        d = os.path.join(src, 'tests', lang, 'testsuite', 'wasm32-wasip1')
        for f in sorted(os.listdir(d)):
            if not f.endswith('.wasm'):
                continue
            name = f[:-5]
            spec = {}
            sj = os.path.join(d, name + '.json')
            if os.path.exists(sj):
                spec = json.load(open(sj))
            case = {'name': 'suite', 'args': list(spec.get('args') or []), 'env': dict(spec.get('env') or {}),
                    'expect': {'exit_code': spec.get('exit_code', 0), 'stdout': spec.get('stdout'), 'stderr': spec.get('stderr')}}
            root = spec.get('root')
            if root:
                rd = os.path.join(dest, 'roots', lang, root)
                if not os.path.isdir(rd):
                    shutil.copytree(os.path.join(d, root), rd, symlinks=True,
                                    ignore=shutil.ignore_patterns('.gitignore', '.keep'))
                    for base, dirs, _ in os.walk(os.path.join(d, root)):      # git does not keep empty directories
                        for x in dirs:
                            os.makedirs(os.path.join(rd, os.path.relpath(os.path.join(base, x), os.path.join(d, root))), exist_ok=True)
                case['root'] = os.path.relpath(rd, dest)
            out = '%s__%s' % ({'assemblyscript': 'as'}.get(lang, lang), name)
            shutil.copyfile(os.path.join(d, f), os.path.join(dest, out + '.wasm'))
            json.dump([case], open(os.path.join(dest, out + '.cases.json'), 'w'), indent=1)
            n += 1
    print('%d programs of %s at %s -> %s' % (n, REPO, COMMIT[:12], dest))


if __name__ == '__main__':
    main()
