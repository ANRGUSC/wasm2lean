#!/usr/bin/env python3
"""Build the Rust track.

  python3 bench/tracks/rust/build.py            build every program under every configuration
  python3 bench/tracks/rust/build.py --check    compile only (one configuration), no split, no manifest

Sources are in bench/tracks/rust/src/{nostd,std}: one file per program, built as a
`cdylib` for `wasm32-unknown-unknown` with `panic=abort`.

  nostd   `#![no_std]` programs with their own panic handler (`unreachable`): integer and
          float code, slices from the caller's memory, enums, traits, recursion.  The panic
          paths are the checks rustc inserts (bounds, overflow in the unoptimised build,
          division, `unwrap`).
  std     programs on the standard library: `Vec`, `String`, `Box`, `Rc`, `BTreeMap`,
          `HashMap`, trait objects, formatting and parsing, iterators.  The module carries
          the allocator (dlmalloc, which obtains its pages with `memory.grow`) and the panic
          machinery of std, which ends in `unreachable` under `panic=abort`.

An exported function is announced by a comment `// @export name(kind, ...)` in front of it;
the kinds are those of bench/harness.mjs.  The split (bench/splits/rust.json) is over
programs, 20% of each of the two groups held out; it is frozen before any development on
the track.  Binaries go to bench/build/rust/ and are not committed.

Needs: rustc with the wasm32-unknown-unknown target (`rustup target add wasm32-unknown-unknown`)
and binaryen's wasm-opt (tools/node_modules).
"""
import argparse, json, os, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
BENCH = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, BENCH)
import track            # noqa: E402
import build as B       # noqa: E402

SRC = os.path.join(HERE, 'src')
OUT = os.path.join(BENCH, 'build', 'rust')

# rustc embeds absolute panic locations in the data section. Keep the
# campaign worktree prefix fixed across checkouts, including Actions.
SOURCE_PREFIX = os.path.dirname(BENCH) + '=/home/user/w2l-H'

# A stack of 64 KiB instead of the default 1 MiB and an initial memory of 4 pages: the stack is
# placed first, so running out of it is a trap and not a silent overwrite.  `__heap_base` is
# exported because the harness writes its input buffers there; std's allocator does not use
# that area (it obtains every page with `memory.grow`), so the buffers and the heap are apart.
BASE = ['rustc', '--edition', '2021', '--target', 'wasm32-unknown-unknown', '--crate-type', 'cdylib',
        '--remap-path-prefix', SOURCE_PREFIX,
        '-C', 'panic=abort', '-C', 'strip=debuginfo', '-C', 'link-arg=-zstack-size=65536',
        '-C', 'link-arg=--initial-memory=262144', '-C', 'link-arg=--export=__heap_base', '-A', 'warnings']
CONFIGS = {
    # the build people debug with: every arithmetic overflow and every debug assertion is a panic
    'rustc-O0': ['-C', 'opt-level=0', '-C', 'debug-assertions=on', '-C', 'overflow-checks=on'],
    'rustc-O1': ['-C', 'opt-level=1'],
    'rustc-O3': ['-C', 'opt-level=3'],
    # the build people ship: optimised for size, the standard library optimised with the program
    'rustc-Os-lto': ['-C', 'opt-level=s', '-C', 'lto=fat', '-C', 'codegen-units=1'],
}
WOPT = [os.path.join(B.TOOLS, '.bin', 'wasm-opt'), '-O3', '--enable-bulk-memory', '--enable-sign-ext',
        '--enable-multivalue', '--enable-nontrapping-float-to-int', '--enable-mutable-globals',
        '--enable-reference-types']


def rustc(cfg, prog, src, out):
    return B.run(BASE + CONFIGS[cfg] + ['--crate-name', prog, '-o', out, src])


def build(prog, fam, src):
    res = {}
    for cfg in CONFIGS:
        out = os.path.join(OUT, fam, '%s__%s.wasm' % (prog, cfg))
        rc, log = rustc(cfg, prog, src, out)
        res[cfg] = (out, rc, log)
    # binaryen applied to the unoptimised build: a second, independent optimiser
    out = os.path.join(OUT, fam, '%s__wopt-O3.wasm' % prog)
    if res['rustc-O0'][1] == 0:
        rc, log = B.run(WOPT + [res['rustc-O0'][0], '-o', out])
    else:
        rc, log = 1, 'no -O0 build'
    res['wopt-O3'] = (out, rc, log)
    return res


def programs():
    for fam in ('nostd', 'std'):
        d = os.path.join(SRC, fam)
        for f in sorted(os.listdir(d)):
            if f.endswith('.rs'):
                yield fam, f[:-3], os.path.join(d, f)


def wasm_exports(path):
    """names of the exported functions and globals of a binary (a minimal reader of the export section)"""
    b = open(path, 'rb').read()

    def uleb(i):
        r = s = 0
        while True:
            c = b[i]; i += 1
            r |= (c & 0x7f) << s; s += 7
            if c < 0x80:
                return r, i
    i, out = 8, {}
    while i < len(b):
        sid = b[i]
        n, i = uleb(i + 1)
        if sid == 7:
            cnt, j = uleb(i)
            for _ in range(cnt):
                ln, j = uleb(j)
                name = b[j:j + ln].decode(); j += ln
                kind = b[j]; _, j = uleb(j + 1)
                out[name] = kind
        i += n
    return out


def check():
    """compile every program once; report compile errors and exports that do not match the annotations"""
    bad = 0
    with tempfile.TemporaryDirectory() as tmp:
        def one(p):
            fam, prog, src = p
            out = os.path.join(tmp, prog + '.wasm')
            rc, log = rustc('rustc-O1', prog, src, out)
            return fam, prog, src, out, rc, log
        with ThreadPoolExecutor(max_workers=2) as ex:
            for fam, prog, src, out, rc, log in ex.map(one, list(programs())):
                if rc != 0:
                    bad += 1
                    print('COMPILE FAIL %s/%s\n%s\n' % (fam, prog, log[:3000]))
                    continue
                ex_ = wasm_exports(out)
                want = [e['name'] for e in track.exports_of(src)]
                missing = [n for n in want if ex_.get(n) != 0]
                extra = [n for n, k in ex_.items() if k == 0 and n not in want]
                note = ''
                if missing or extra or '__heap_base' not in ex_ or len(want) != len(set(want)):
                    bad += 1
                    note = '  MISMATCH missing=%s not announced=%s heap_base=%s' % (missing, extra, '__heap_base' in ex_)
                print('%-6s %-12s exports=%2d bytes=%6d%s' % (fam, prog, len(want), os.path.getsize(out), note))
    print('programs with a problem:', bad)
    return bad


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--check', action='store_true')
    ap.add_argument('--programs', nargs='+', help='build only these programs and verify the frozen manifest')
    a = ap.parse_args()
    if a.check:
        raise SystemExit(1 if check() else 0)
    jobs, sources, strata = [], {}, {}
    for fam, prog, path in programs():
        os.makedirs(os.path.join(OUT, fam), exist_ok=True)
        sources[prog] = track.sha256_file(path)
        strata[prog] = fam
        jobs.append((fam, prog, path))
    split = track.freeze('rust', sources, strata,
                         note='hand-written Rust programs (no_std and std) for wasm32-unknown-unknown; frozen after the '
                              'sources compiled and before any of them was lifted, run or proved against')

    if a.programs:
        jobs = [j for j in jobs if j[1] in a.programs]
        if {j[1] for j in jobs} != set(a.programs):
            ap.error('unknown Rust program')

    def do(job):
        fam, prog, src = job
        return fam, prog, src, track.exports_of(src), build(prog, fam, src)
    modules, failures = [], []
    with ThreadPoolExecutor(max_workers=2) as ex:
        for fam, prog, src, exps, res in ex.map(do, jobs):
            for cfg, (out, rc, log) in res.items():
                mid = 'rust/%s/%s' % (prog, cfg)
                if rc != 0:
                    failures.append((mid, log))
                    continue
                modules.append({'id': mid, 'family': fam, 'prog': prog, 'cfg': cfg,
                                'wasm': os.path.relpath(out, BENCH), 'src': os.path.relpath(src, BENCH),
                                'split': split[prog], 'exports': exps, 'bytes': os.path.getsize(out)})
    print('total modules', len(modules), 'build failures', len(failures))
    for mid, log in failures:
        print('BUILD FAIL', mid, '::', log[:400].replace('\n', ' | '))
    if failures:
        raise SystemExit(1)
    if a.programs:
        with open(track.manifest_path('rust')) as f:
            expected = [m for m in json.load(f)['modules'] if m['prog'] in a.programs]
        if modules != expected:
            raise SystemExit('rebuilt modules differ from the frozen manifest')
    else:
        track.write_manifest('rust', modules)


if __name__ == '__main__':
    main()
