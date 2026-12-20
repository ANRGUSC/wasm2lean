#!/usr/bin/env python3
"""Build the five corpus binaries the negative controls start from, and nothing else.

  python3 bench/ci_build.py

bench/build.py builds the whole corpus and needs every toolchain (clang, zig, AssemblyScript,
wabt).  The controls (bench/controls.py) mutate certificates of five modules; this builds
those five with the recipes of bench/build.py, so that the fast subset (bench/ci.sh) needs
clang and wabt only.  The manifest and the split are not touched.
"""
import os, sys

ROOT = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, ROOT)
import build as B   # noqa: E402

NEEDED = [('c', 'gcd_lcm', 'clang-O2'), ('c', 'switch_dense', 'clang-O2'), ('c', 'callback', 'clang-O0'),
          ('c', 'outparams', 'clang-O0'), ('wat', 'w_host', 'wat')]


def main():
    bad = 0
    for fam, prog, cfg in NEEDED:
        ext = B.FAMILIES[fam][0]
        src = os.path.join(B.SRC, fam, prog + ext)
        out = os.path.join(B.OUT, fam, '%s__%s.wasm' % (prog, cfg))
        os.makedirs(os.path.dirname(out), exist_ok=True)
        exps = B.exports_of(src)
        if fam == 'c':
            rc, log = B.run(B.C_CONFIGS[cfg](src, out, exps))
        else:
            rc, log = B.build_wat(prog, src, exps)['wat'][1:]
        print('%-34s %s' % (os.path.relpath(out, ROOT), 'ok' if rc == 0 else 'FAILED: ' + log[:300]))
        bad += rc != 0
    sys.exit(1 if bad else 0)


if __name__ == '__main__':
    main()
