#!/usr/bin/env python3
"""Build the SIMD track.

  python3 bench/tracks/simd/build.py

Sources are in bench/tracks/simd/src/{c,wat,as,zig}.  The C family has hand-written
intrinsics (`vi_*`) and scalar code left to the vectoriser (`va_*`).  The split
(bench/splits/simd.json) is over programs, 20% of every family held out; it was frozen
after the vector semantics and the lifting rules were written and before anything of this
track was lifted.  Binaries go to bench/build/simd/ and are not committed.
"""
import os, sys
from concurrent.futures import ThreadPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
BENCH = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, BENCH)
import track            # noqa: E402
import build as B       # noqa: E402

SRC = os.path.join(HERE, 'src')
OUT = os.path.join(BENCH, 'build', 'simd')
B.OUT = OUT
CLANG = ['clang', '--target=wasm32']
X = ['-fno-builtin', '-msimd128']
C_CONFIGS = {
    'clang-O0': lambda s, o, e: B.c_cmd(CLANG, '-O0', X, s, o, e),
    'clang-O2': lambda s, o, e: B.c_cmd(CLANG, '-O2', X, s, o, e),
    'clang-O3': lambda s, o, e: B.c_cmd(CLANG, '-O3', X, s, o, e),
    'clang-Os': lambda s, o, e: B.c_cmd(CLANG, '-Os', X, s, o, e),
    'zigcc-O3': lambda s, o, e: B.c_cmd(B.ZIG + ['cc', '-target', 'wasm32-freestanding'], '-O3', X, s, o, e),
}


def build_c(prog, src, exps):
    res = {}
    for cfg, mk in C_CONFIGS.items():
        out = os.path.join(OUT, 'c', '%s__%s.wasm' % (prog, cfg))
        rc, log = B.run(mk(src, out, exps))
        res[cfg] = (out, rc, log)
    out = os.path.join(OUT, 'c', '%s__wopt-O3.wasm' % prog)
    rc, log = B.run([os.path.join(B.TOOLS, '.bin', 'wasm-opt'), '-O3', '--enable-simd', '--enable-bulk-memory', '--enable-sign-ext',
                     '--enable-multivalue', '--enable-nontrapping-float-to-int', res['clang-O0'][0], '-o', out])
    res['wopt-O3'] = (out, rc, log)
    return res


def build_zig(prog, src, exps):
    res = {}
    for cfg, mode in (('zig-ReleaseSmall', 'ReleaseSmall'), ('zig-ReleaseFast', 'ReleaseFast')):
        out = os.path.join(OUT, 'zig', '%s__%s.wasm' % (prog, cfg))
        cache = os.path.join(OUT, 'zig-cache')
        rc, log = B.run(B.ZIG + ['build-exe', src, '-target', 'wasm32-freestanding', '-mcpu=generic+simd128', '-O', mode,
                                 '-fno-entry', '-rdynamic', '--export=__heap_base', '--stack', '16384', '--initial-memory=131072',
                                 '-fstrip', '--cache-dir', cache, '--global-cache-dir', cache, '-femit-bin=' + out])
        res[cfg] = (out, rc, log)
    return res


def build_as(prog, src, exps):
    res = {}
    for cfg, opt in (('asc-O0', '-O0'), ('asc-O3', '-O3')):
        out = os.path.join(OUT, 'as', '%s__%s.wasm' % (prog, cfg))
        rc, log = B.run([os.path.join(B.TOOLS, '.bin', 'asc'), src, '-o', out, '--runtime', 'stub', opt, '--enable', 'simd',
                         '--initialMemory', '1', '--exportTable'])
        res[cfg] = (out, rc, log)
    return res


FAMILIES = {'c': ('.c', build_c), 'zig': ('.zig', build_zig), 'as': ('.ts', build_as), 'wat': ('.wat', B.build_wat)}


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
                strata[prog] = ('c-' + prog[:2]) if fam == 'c' else fam
                jobs.append((fam, prog, path, fn))

    def do(job):
        fam, prog, src, fn = job
        exps = track.exports_of(src)
        return fam, prog, src, exps, fn(prog, src, exps)
    with ThreadPoolExecutor(max_workers=2) as ex:
        built = list(ex.map(do, jobs))
    failures = [('simd/%s/%s' % (prog, cfg), log) for _, prog, _, _, res in built for cfg, (_, rc, log) in res.items() if rc != 0]
    for mid, log in failures:
        print('BUILD FAIL', mid, '::', log[:400].replace('\n', ' | '))
    if failures:        # before the split is frozen
        raise SystemExit(1)
    split = track.freeze('simd', sources, strata, note='vector programs; frozen before anything of the track was lifted')
    modules = [{'id': 'simd/%s/%s' % (prog, cfg), 'family': fam, 'prog': prog, 'cfg': cfg,
                'wasm': os.path.relpath(out, BENCH), 'src': os.path.relpath(src, BENCH),
                'split': split[prog], 'exports': exps, 'bytes': os.path.getsize(out)}
               for fam, prog, src, exps, res in built for cfg, (out, rc, log) in res.items()]
    by = {}
    for m in modules:
        by.setdefault((m['split'], m['family']), []).append(m)
    for k in sorted(by):
        print('%-8s %-4s modules=%d programs=%d exports=%d' % (
            k[0], k[1], len(by[k]), len(set(m['prog'] for m in by[k])), sum(len(m['exports']) for m in by[k])))
    print('total modules', len(modules))
    track.write_manifest('simd', modules)


if __name__ == '__main__':
    main()
