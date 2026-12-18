#!/usr/bin/env python3
"""Build the Rust WASI track: complete Rust programs for `wasm32-wasip1`.

  python3 bench/tracks/rustwasi/build.py            build every program under every configuration
  python3 bench/tracks/rustwasi/build.py --check    compile once and run every case under Node and
                                                    wasmtime only; no split, no manifest

Sources are in bench/tracks/rustwasi/src: one file per program, a `main` on Rust's standard
library.  The programs are about the two things every Rust binary carries and the first Rust
programs of the WASI track only touched: the allocator (dlmalloc behind `Vec`, `String`, `Box`,
`Rc`, the collections; blocks of many sizes, growth of the memory, requests that are refused)
and the panic paths (the message written to standard error through the panic hook, then
`unreachable` under `panic=abort`; exits from nested calls, errors returned from `main`,
`abort`).  The test cases of a program (arguments, environment, standard input, files) are in
bench/tracks/rustwasi/cases/<program>.json.

Builds:

  rustc-O0       unoptimised, with overflow checks and debug assertions: every arithmetic
                 overflow of the program's own code is a panic
  rustc-O2       the release profile
  rustc-Oz-lto   optimised for size with the standard library (fat LTO, one codegen unit)

The split (bench/splits/rustwasi.json) is over programs, 20% held out.  It was frozen when the
programs had only been compiled and run under the two reference runtimes (Node and wasmtime),
before any of them was lifted or run on the model of lean/Wasm2Lean/Wasi.lean.  A program on
which the two runtimes disagree with each other would have been moved out before the freeze;
there was none.  The evaluation is `python3 bench/wasi.py eval --track rustwasi --split dev`.

Needs rustc with the wasm32-wasip1 target (`rustup target add wasm32-wasip1`), Node 22 and
wasmtime (tools/fetch_wasi_tools.sh).  Binaries go to bench/build/rustwasi/ and are not committed.
"""
import argparse, json, os, sys, tempfile
from concurrent.futures import ThreadPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
BENCH = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, BENCH)
import track            # noqa: E402
import build as B       # noqa: E402

SRC = os.path.join(HERE, 'src')
CASES = os.path.join(HERE, 'cases')
OUT = os.path.join(BENCH, 'build', 'rustwasi')

# `--remap-path-prefix`: the panic message names the source file; without the prefix of this
# checkout the binaries do not depend on where the repository lies
BASE = ['rustc', '--edition', '2021', '--target', 'wasm32-wasip1', '-C', 'panic=abort', '-C', 'strip=symbols',
        '--remap-path-prefix', SRC + '=src', '-A', 'warnings']
CONFIGS = {
    'rustc-O0': ['-C', 'opt-level=0', '-C', 'debug-assertions=on', '-C', 'overflow-checks=on'],
    'rustc-O2': ['-C', 'opt-level=2'],
    'rustc-Oz-lto': ['-C', 'opt-level=z', '-C', 'lto=fat', '-C', 'codegen-units=1'],
}


def rustc(cfg, prog, src, out):
    return B.run(BASE + CONFIGS[cfg] + ['--crate-name', prog, '-o', out, src])


def programs():
    for f in sorted(os.listdir(SRC)):
        if f.endswith('.rs'):
            prog = f[:-3]
            cases = os.path.join(CASES, prog + '.json')
            if not os.path.exists(cases):
                raise SystemExit('no cases file for ' + prog)
            yield prog, os.path.join(SRC, f), cases


def check(only=None, verbose=False):
    """compile (rustc-O0 and rustc-O2) and run every case under the two reference runtimes"""
    import wasi as W
    bad = 0
    with tempfile.TemporaryDirectory() as tmp:
        for prog, src, cases in programs():
            if only and only not in prog:
                continue
            for cfg in ('rustc-O0', 'rustc-O2'):
                out = os.path.join(tmp, '%s__%s.wasm' % (prog, cfg))
                rc, log = rustc(cfg, prog, src, out)
                if rc != 0:
                    bad += 1
                    print('COMPILE FAIL %s %s\n%s\n' % (prog, cfg, log[:3000]))
                    break
                for case in json.load(open(cases)):
                    work = os.path.join(tmp, 'work')
                    a = W.run_node(out, case, work, 60)
                    b = W.run_wasmtime(out, case, work, 60)
                    ok = W.same(a, b)
                    bad += not ok
                    so = bytes.fromhex(a['stdout']).decode('utf8', 'replace')
                    se = bytes.fromhex(a['stderr']).decode('utf8', 'replace')
                    print('%-16s %-9s %-18s %-5s %-4s out %5d err %4d  %s' % (
                        prog, cfg, case.get('name'), a['status'], a['code'] if a['status'] == 'exit' else '',
                        len(so), len(se), '' if ok else 'RUNTIMES DISAGREE: wasmtime %s %s' % (b['status'], b['code'])))
                    if verbose or not ok:
                        print('    stdout: ' + so[-600:].replace('\n', '\n            '))
                        print('    stderr: ' + se[-400:].replace('\n', '\n            '))
                        if not ok:
                            print('    wasmtime stdout: ' + bytes.fromhex(b['stdout']).decode('utf8', 'replace')[-300:])
                            print('    wasmtime stderr: ' + bytes.fromhex(b['stderr']).decode('utf8', 'replace')[-300:])
    print('problems:', bad)
    return bad


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--check', action='store_true')
    ap.add_argument('--only', default=None)
    ap.add_argument('-v', action='store_true')
    a = ap.parse_args()
    if a.check:
        raise SystemExit(1 if check(a.only, a.v) else 0)
    os.makedirs(OUT, exist_ok=True)
    jobs, sources = [], {}
    for prog, src, cases in programs():
        # the split entry covers the source and its cases: neither may change afterwards
        sources[prog] = track.sha256_file(src) + ':' + track.sha256_file(cases)
        jobs.append((prog, src, cases))
    split = track.freeze('rustwasi', sources, None,
                         note='complete Rust programs for wasm32-wasip1 with their test cases (allocator and panic paths); '
                              'frozen after compiling them and running them under Node and wasmtime only, before any of '
                              'them was lifted or run on the model; the hash of an entry is sha256(source):sha256(cases)')

    def do(job):
        prog, src, cases = job
        res = {}
        for cfg in CONFIGS:
            out = os.path.join(OUT, '%s__%s.wasm' % (prog, cfg))
            rc, log = rustc(cfg, prog, src, out)
            res[cfg] = (out, rc, log)
        return prog, src, cases, res
    modules, failures = [], []
    with ThreadPoolExecutor(max_workers=2) as ex:
        for prog, src, cases, res in ex.map(do, jobs):
            for cfg, (out, rc, log) in res.items():
                mid = 'rustwasi/%s/%s' % (prog, cfg)
                if rc != 0:
                    failures.append((mid, log))
                    continue
                modules.append({'id': mid, 'family': 'rust', 'prog': prog, 'cfg': cfg,
                                'wasm': os.path.relpath(out, BENCH), 'src': os.path.relpath(src, BENCH),
                                'cases_file': os.path.relpath(cases, BENCH),
                                'split': split[prog], 'exports': [], 'ncases': len(json.load(open(cases))),
                                'bytes': os.path.getsize(out)})
    by = {}
    for m in modules:
        by.setdefault(m['split'], []).append(m)
    for k in sorted(by):
        print('%-8s modules=%d programs=%d items=%d bytes=%d' % (
            k, len(by[k]), len(set(m['prog'] for m in by[k])), sum(m['ncases'] for m in by[k]), sum(m['bytes'] for m in by[k])))
    print('total modules', len(modules), 'items', sum(m['ncases'] for m in modules), 'build failures', len(failures))
    for mid, log in failures:
        print('BUILD FAIL', mid, '::', log[:400].replace('\n', ' | '))
    if failures:
        raise SystemExit(1)
    json.dump({'track': 'rustwasi', 'modules': modules}, open(track.manifest_path('rustwasi'), 'w'), indent=1)


if __name__ == '__main__':
    main()
