#!/usr/bin/env python3
"""Build the WASI track.

  python3 bench/tracks/wasi/build.py

Sources are in bench/tracks/wasi/src/{c,rust,zig,wat}: complete programs with a
`_start`, written against WASI preview 1 (through wasi-libc, Rust's std, Zig's std,
or by hand).  Every program is built under every configuration of its family; the
test cases of a program (arguments, environment, standard input, files) are in
bench/tracks/wasi/cases/<program>.json.

The split (bench/splits/wasi.json) is over programs, 20% of every family held out.
It was frozen when the programs had only been compiled and run under the two
reference runtimes (Node and wasmtime), before any of them was run on the model of
lean/Wasm2Lean/Wasi.lean.  Programs on which the two runtimes disagree with each
other were moved to bench/tracks/wasi/divergent/ before the freeze (see its README).

Toolchains: wasi-sdk 29 ($WASI_SDK or tools/wasi-sdk, see tools/fetch_wasi_tools.sh),
zig 0.14 (the `ziglang` wheel), rustc with the wasm32-wasip1 target, wabt.
Binaries go to bench/build/wasi/ and are not committed.
"""
import json, os, shutil, sys
from concurrent.futures import ThreadPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
BENCH = os.path.dirname(os.path.dirname(HERE))
TOP = os.path.dirname(BENCH)
sys.path.insert(0, BENCH)
import track            # noqa: E402
import build as B       # noqa: E402

SRC = os.path.join(HERE, 'src')
CASES = os.path.join(HERE, 'cases')
OUT = os.path.join(BENCH, 'build', 'wasi')


def wasi_sdk():
    for d in (os.environ.get('WASI_SDK'), os.path.join(TOP, 'tools', 'wasi-sdk'), '/home/user/dl/wasi-sdk'):
        if d and os.path.exists(os.path.join(d, 'bin', 'clang')):
            return d
    raise SystemExit('wasi-sdk not found: run tools/fetch_wasi_tools.sh or set WASI_SDK')


def build_c(prog, src):
    sdk = wasi_sdk()
    res = {}
    for cfg, cmd in (
            ('wasisdk-O2', [os.path.join(sdk, 'bin', 'clang'), '-O2', '-Wl,--strip-all']),
            ('zigcc-Os', B.ZIG + ['cc', '-target', 'wasm32-wasi', '-Os', '-s'])):
        out = os.path.join(OUT, 'c', '%s__%s.wasm' % (prog, cfg))
        rc, log = B.run(cmd + [src, '-o', out])
        res[cfg] = (out, rc, log)
    return res


def build_rust(prog, src):
    res = {}
    base = ['rustc', '--edition', '2021', '--target', 'wasm32-wasip1', '-C', 'strip=symbols', '-C', 'panic=abort',
            '--crate-name', prog]
    for cfg, extra in (
            ('rustc-O3', ['-C', 'opt-level=3']),
            ('rustc-Os-lto', ['-C', 'opt-level=s', '-C', 'lto=fat', '-C', 'codegen-units=1'])):
        out = os.path.join(OUT, 'rust', '%s__%s.wasm' % (prog, cfg))
        rc, log = B.run(base + extra + [src, '-o', out])
        res[cfg] = (out, rc, log)
    return res


def build_zig(prog, src):
    res = {}
    for cfg, mode in (('zig-ReleaseSmall', 'ReleaseSmall'), ('zig-ReleaseSafe', 'ReleaseSafe')):
        out = os.path.join(OUT, 'zig', '%s__%s.wasm' % (prog, cfg))
        cache = os.path.join(OUT, 'zig', '.cache')
        rc, log = B.run(B.ZIG + ['build-exe', '-target', 'wasm32-wasi', '-O', mode, '-fstrip', src,
                                 '-femit-bin=' + out, '--cache-dir', cache, '--global-cache-dir', cache])
        res[cfg] = (out, rc, log)
    return res


def build_wat(prog, src):
    out = os.path.join(OUT, 'wat', '%s__wat.wasm' % prog)
    rc, log = B.run([shutil.which('wat2wasm') or 'wat2wasm', src, '-o', out])
    return {'wat': (out, rc, log)}


FAMILIES = {'c': ('.c', build_c), 'rust': ('.rs', build_rust), 'zig': ('.zig', build_zig), 'wat': ('.wat', build_wat)}


def main():
    jobs, sources, strata = [], {}, {}
    for fam, (ext, fn) in FAMILIES.items():
        os.makedirs(os.path.join(OUT, fam), exist_ok=True)
        d = os.path.join(SRC, fam)
        for f in sorted(os.listdir(d)):
            if f.endswith(ext):
                prog = f[:-len(ext)]
                path = os.path.join(d, f)
                cases = os.path.join(CASES, prog + '.json')
                if not os.path.exists(cases):
                    raise SystemExit('no cases file for ' + prog)
                # the split entry covers the source and its cases: neither may change afterwards
                sources[prog] = track.sha256_file(path) + ':' + track.sha256_file(cases)
                strata[prog] = fam
                jobs.append((fam, prog, path, fn))
    if '--no-freeze' in sys.argv:
        split = track.decide('wasi', {f: [p for p in strata if strata[p] == f] for f in FAMILIES})
    else:
        split = track.freeze('wasi', sources, strata,
                             note='complete WASI preview 1 programs with their test cases; frozen after compiling them '
                                  'and running them under Node and wasmtime only, before any of them was run on '
                                  'the model; the hash of an entry is sha256(source):sha256(cases)')

    def do(job):
        fam, prog, src, fn = job
        return fam, prog, src, fn(prog, src)
    modules, failures = [], []
    with ThreadPoolExecutor(max_workers=3) as ex:
        for fam, prog, src, res in ex.map(do, jobs):
            for cfg, (out, rc, log) in res.items():
                mid = 'wasi/%s/%s' % (prog, cfg)
                if rc != 0:
                    failures.append((mid, log))
                    continue
                ncases = len(json.load(open(os.path.join(CASES, prog + '.json'))))
                modules.append({'id': mid, 'family': fam, 'prog': prog, 'cfg': cfg,
                                'wasm': os.path.relpath(out, BENCH), 'src': os.path.relpath(src, BENCH),
                                'cases_file': os.path.relpath(os.path.join(CASES, prog + '.json'), BENCH),
                                'split': split[prog], 'exports': [], 'cases': None, 'ncases': ncases,
                                'bytes': os.path.getsize(out)})
    for m in modules:
        del m['cases']
    by = {}
    for m in modules:
        by.setdefault((m['split'], m['family']), []).append(m)
    for k in sorted(by):
        print('%-8s %-5s modules=%d programs=%d items=%d bytes=%d' % (
            k[0], k[1], len(by[k]), len(set(m['prog'] for m in by[k])), sum(m['ncases'] for m in by[k]),
            sum(m['bytes'] for m in by[k])))
    print('total modules', len(modules), 'items', sum(m['ncases'] for m in modules), 'build failures', len(failures))
    for mid, log in failures:
        print('BUILD FAIL', mid, '::', log[:1500].replace('\n', ' | '))
    if failures:
        raise SystemExit(1)
    if '--no-freeze' not in sys.argv:
        track.write_manifest('wasi', modules)
    else:
        json.dump({'modules': modules}, open(os.path.join(OUT, 'manifest-nofreeze.json'), 'w'), indent=1)


if __name__ == '__main__':
    main()
