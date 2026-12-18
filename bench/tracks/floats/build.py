#!/usr/bin/env python3
"""Build the floats track.

  python3 bench/tracks/floats/build.py

Sources are in bench/tracks/floats/src/{c,wat,as,zig}; every program is built under
every configuration of its family.  The split (bench/splits/floats.json) is over
programs, 20% of every family held out; it was frozen before any float semantics
existed.  Binaries go to bench/build/floats/ and are not committed.
"""
import os, sys
from concurrent.futures import ThreadPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
BENCH = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, BENCH)
import track            # noqa: E402
import build as B       # noqa: E402

SRC = os.path.join(HERE, 'src')
OUT = os.path.join(BENCH, 'build', 'floats')
B.OUT = OUT             # the family builders of bench/build.py write below B.OUT

CLANG = ['clang', '--target=wasm32']
C_CONFIGS = {
    'clang-O0': lambda s, o, e: B.c_cmd(CLANG, '-O0', ['-fno-builtin'], s, o, e),
    'clang-O2': lambda s, o, e: B.c_cmd(CLANG, '-O2', ['-fno-builtin'], s, o, e),
    # float-to-integer casts as saturating instructions instead of guarded trapping ones
    'clang-O2-sat': lambda s, o, e: B.c_cmd(CLANG, '-O2', ['-fno-builtin', '-mnontrapping-fptoint'], s, o, e),
    'clang-Os': lambda s, o, e: B.c_cmd(CLANG, '-Os', ['-fno-builtin'], s, o, e),
    'zigcc-O2': lambda s, o, e: B.c_cmd(B.ZIG + ['cc', '-target', 'wasm32-freestanding'], '-O2', ['-fno-builtin'], s, o, e),
}


def build_c(prog, src, exps):
    res = {}
    for cfg, mk in C_CONFIGS.items():
        out = os.path.join(OUT, 'c', '%s__%s.wasm' % (prog, cfg))
        rc, log = B.run(mk(src, out, exps))
        res[cfg] = (out, rc, log)
    o0 = res['clang-O0'][0]
    out = os.path.join(OUT, 'c', '%s__wopt-O3.wasm' % prog)
    if res['clang-O0'][1] == 0:
        rc, log = B.run([os.path.join(B.TOOLS, '.bin', 'wasm-opt'), '-O3', '--enable-bulk-memory', '--enable-sign-ext',
                         '--enable-multivalue', '--enable-nontrapping-float-to-int', o0, '-o', out])
    else:
        rc, log = 1, 'no -O0 build'
    res['wopt-O3'] = (out, rc, log)
    return res


FAMILIES = {'c': ('.c', build_c), 'zig': ('.zig', B.build_zig), 'as': ('.ts', B.build_as), 'wat': ('.wat', B.build_wat)}


def main():
    jobs, sources, strata = [], {}, {}
    for fam, (ext, fn) in FAMILIES.items():
        os.makedirs(os.path.join(OUT, fam), exist_ok=True)
        d = os.path.join(SRC, fam)
        for f in sorted(os.listdir(d)):
            if f.endswith(ext):
                prog = f[:-len(ext)]
                path = os.path.join(d, f)
                sources[prog] = track.sha256_file(path)
                strata[prog] = fam
                jobs.append((fam, prog, path, fn))
    split = track.freeze('floats', sources, strata,
                         note='hand-written float programs; frozen before any float semantics existed')

    def do(job):
        fam, prog, src, fn = job
        exps = track.exports_of(src)
        return fam, prog, src, exps, fn(prog, src, exps)
    modules, failures = [], []
    with ThreadPoolExecutor(max_workers=2) as ex:
        for fam, prog, src, exps, res in ex.map(do, jobs):
            for cfg, (out, rc, log) in res.items():
                mid = 'floats/%s/%s' % (prog, cfg)
                if rc != 0:
                    failures.append((mid, log))
                    continue
                modules.append({'id': mid, 'family': fam, 'prog': prog, 'cfg': cfg,
                                'wasm': os.path.relpath(out, BENCH), 'src': os.path.relpath(src, BENCH),
                                'split': split[prog], 'exports': exps, 'bytes': os.path.getsize(out)})
    by = {}
    for m in modules:
        by.setdefault((m['split'], m['family']), []).append(m)
    for k in sorted(by):
        print('%-8s %-4s modules=%d programs=%d exports=%d' % (
            k[0], k[1], len(by[k]), len(set(m['prog'] for m in by[k])), sum(len(m['exports']) for m in by[k])))
    print('total modules', len(modules), 'build failures', len(failures))
    for mid, log in failures:
        print('BUILD FAIL', mid, '::', log[:400].replace('\n', ' | '))
    if failures:
        raise SystemExit(1)
    track.write_manifest('floats', modules)


if __name__ == '__main__':
    main()
