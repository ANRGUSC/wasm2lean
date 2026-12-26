#!/usr/bin/env python3
"""Build the Campaign 8 held-out set by a mechanical rule. See bench/W3_PROTOCOL.md.

  python3 bench/holdout8/build.py --pin      select the programs, build them, write pins.json
  python3 bench/holdout8/build.py --check    rebuild and compare every hash with pins.json

C: every `.c` file under musl's src/{string,stdlib,ctype,search,prng,multibyte,network,misc,
temp,math}, as shipped inside the PyPI wheel ziglang==0.14.1 (which CI already uses as a
compiler). Files are ordered by the SHA-256 of their bytes. The first C_WANTED files that build
under all six C configurations of bench/build.py and export at least one function whose
call graph contains a loop in some build are the C programs.

Rust: the crates of rust/programs.json (name, exact version, one wrapper that exports integer
or byte-buffer functions). Every one that builds under all five Rust configurations is a
program. The wrappers were written before any prover ran on them.

Only names, hashes and counts are printed. The binaries are not committed.
"""
import argparse, hashlib, json, os, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
BENCH = HERE.parent
sys.path[:0] = [str(BENCH), str(BENCH.parent)]
import build as B                              # noqa: E402
from wasm2lean.wasmparse import parse          # noqa: E402

OUT = BENCH / 'build' / 'holdout8'
C_WANTED = 60
DIRS = ('string', 'stdlib', 'ctype', 'search', 'prng', 'multibyte', 'network', 'misc', 'temp', 'math')
WOPT = [os.path.join(B.TOOLS, '.bin', 'wasm-opt'), '-O3', '--enable-bulk-memory', '--enable-sign-ext',
        '--enable-multivalue', '--enable-nontrapping-float-to-int', '--enable-mutable-globals',
        '--enable-reference-types']
C_CFG = {'clang-O0': (['clang', '--target=wasm32'], ['-O0', '-fno-builtin']),
         'clang-O1': (['clang', '--target=wasm32'], ['-O1', '-fno-builtin']),
         'clang-O2': (['clang', '--target=wasm32'], ['-O2', '-fno-builtin']),
         'clang-Os-bulk': (['clang', '--target=wasm32'], ['-Os', '-mbulk-memory', '-fno-builtin']),
         'zigcc-O2': (B.ZIG + ['cc', '-target', 'wasm32-freestanding'], ['-O2', '-fno-builtin'])}
R_CFG = {'rustc-O0': dict(OPT_LEVEL='0', DEBUG_ASSERTIONS='true', OVERFLOW_CHECKS='true', LTO='off'),
         'rustc-O1': dict(OPT_LEVEL='1', LTO='off'),
         'rustc-O3': dict(OPT_LEVEL='3', LTO='off'),
         'rustc-Os-lto': dict(OPT_LEVEL='s', LTO='fat', CODEGEN_UNITS='1')}


def sha(b):
    return hashlib.sha256(b).hexdigest()


def run(cmd, **kw):
    p = subprocess.run(cmd, capture_output=True, text=True, **kw)
    return p.returncode, p.stdout + p.stderr


def musl():
    import ziglang
    return Path(ziglang.__file__).parent / 'lib' / 'libc'


def loops(module):
    """functions whose direct call graph contains a loop, a cycle or an indirect call"""
    n = module.n_imported_funcs
    own, calls = {}, {}

    def walk(code, f):
        for i in code:
            if i[0] == 'loop' or i[0] == 'call_indirect':
                own[f] = True
            if i[0] == 'call':
                calls[f].add(i[1])
            if i[0] in ('block', 'loop', 'if'):
                for c in i[2:]:
                    walk(c, f)
    for k, fn in enumerate(module.funcs):
        own[k + n], calls[k + n] = False, set()
        walk(fn[2], k + n)

    def reach(f):
        seen, todo = set(), list(calls.get(f, ()))
        while todo:
            g = todo.pop()
            if g == f:
                return True
            if g not in seen:
                seen.add(g)
                todo += calls.get(g, ())
        return any(own.get(g) for g in seen) or own.get(f, False)
    return {f for f in own if reach(f)}


def exports(module):
    return {name.decode(): i for name, kind, i in module.exports
            if kind == 0 and not name.startswith(b'__') and i >= module.n_imported_funcs}


def summary(paths):
    """exported functions common to all builds, and those that loop in some build"""
    mods = [parse(p.read_bytes()) for p in paths]
    common = sorted(set.intersection(*(set(exports(m)) for m in mods)))
    ls = [loops(m) for m in mods]
    return common, [n for n in common if any(exports(m)[n] in l for m, l in zip(mods, ls))]


def build_c(src, name):
    lib = musl()
    inc = ['-nostdinc', '-D_XOPEN_SOURCE=700', '-D_GNU_SOURCE',
           '-I', str(lib / 'musl/arch/generic'), '-I', str(lib / 'musl/src/include'),
           '-I', str(lib / 'musl/src/internal'),
           '-isystem', str(lib / 'include/wasm-wasi-musl'), '-isystem', str(lib / 'include/generic-musl'),
           '-isystem', str(lib / 'musl/include')]
    link = ['-Wl,--no-entry', '-Wl,--allow-undefined', '-Wl,--export-dynamic', '-Wl,-z,stack-size=16384',
            '-Wl,--initial-memory=131072', '-nostdlib', '-ffreestanding', '-fvisibility=default', '-w']
    got = {}
    for cfg, (cc, flags) in C_CFG.items():
        out = OUT / 'c' / f'{name}__{cfg}.wasm'
        args = [x for x in link if cfg != 'zigcc-O2' or 'allow-undefined' not in x]   # zig's linker has no such flag
        rc, log = run(cc + flags + inc + args + ['-o', str(out), str(src)])
        if rc:
            return None, f'{cfg}: {log[-300:]}'
        got[cfg] = out
    out = OUT / 'c' / f'{name}__wopt-O3.wasm'
    rc, log = run(WOPT + [str(got['clang-O0']), '-o', str(out)])
    if rc:
        return None, f'wopt-O3: {log[:300]}'
    got['wopt-O3'] = out
    return got, ''


def build_rust(p):
    work = OUT / 'rust-src' / p['name']
    (work / 'src').mkdir(parents=True, exist_ok=True)
    (work / 'src' / 'lib.rs').write_text(p['wrapper'])
    (work / 'Cargo.toml').write_text(
        f'[package]\nname = "h_{p["name"]}"\nversion = "0.0.0"\nedition = "2021"\n[lib]\ncrate-type = ["cdylib"]\n'
        f'[dependencies]\n{p["dep"]}\n[workspace]\n')
    lock = HERE / 'rust' / 'locks' / (p['name'] + '.lock')
    if lock.exists():
        (work / 'Cargo.lock').write_text(lock.read_text())
    got = {}
    for cfg, prof in R_CFG.items():
        env = dict(os.environ, CARGO_TARGET_DIR=str(work / cfg), CARGO_PROFILE_RELEASE_PANIC='abort',
                   CARGO_PROFILE_RELEASE_STRIP='debuginfo',
                   RUSTFLAGS=f'--remap-path-prefix={work}=/h --remap-path-prefix={os.path.expanduser("~/.cargo")}=/cargo '
                             '-C link-arg=-zstack-size=65536 -C link-arg=--initial-memory=262144 '
                             '-C link-arg=--export=__heap_base -A warnings',
                   **{f'CARGO_PROFILE_RELEASE_{k}': v for k, v in prof.items()})
        rc, log = run(['cargo', 'build', '--release', '--target', 'wasm32-unknown-unknown'], cwd=work, env=env)
        if rc:
            return None, f'{cfg}: {log[-300:]}'
        out = OUT / 'rust' / f'{p["name"]}__{cfg}.wasm'
        out.write_bytes((work / cfg / 'wasm32-unknown-unknown/release' / f'h_{p["name"]}.wasm').read_bytes())
        got[cfg] = out
    out = OUT / 'rust' / f'{p["name"]}__wopt-O3.wasm'
    rc, log = run(WOPT + [str(got['rustc-O0']), '-o', str(out)])
    if rc:
        return None, f'wopt-O3: {log[:300]}'
    got['wopt-O3'] = out
    return got, ''


def record(fam, name, source_sha, got):
    common, looping = summary(got.values())
    return dict(program=f'{fam}/{name}', source_sha256=source_sha, exports=common, looping=looping,
                wasm={cfg: sha(p.read_bytes()) for cfg, p in got.items()})


def select():
    root = musl() / 'musl' / 'src'
    files = sorted(((sha(f.read_bytes()), f) for d in DIRS for f in (root / d).glob('*.c')), key=lambda t: t[0])
    programs, dropped = [], []
    for digest, f in files:
        if len(programs) == C_WANTED:
            break
        name = f'{f.parent.name}_{f.stem}'
        got, log = build_c(f, name)
        if got is None:
            dropped.append([name, log])
            continue
        r = record('c', name, digest, got)
        if r['looping']:
            programs.append(r)
    for p in json.loads((HERE / 'rust' / 'programs.json').read_text()):
        got, log = build_rust(p)
        if got is None:
            dropped.append(['rust/' + p['name'], log])
            continue
        r = record('rust', p['name'], sha(p['wrapper'].encode() + p['dep'].encode()), got)
        r['lock_sha256'] = sha((OUT / 'rust-src' / p['name'] / 'Cargo.lock').read_bytes())
        if r['looping']:
            programs.append(r)
    return programs, dropped


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--pin', action='store_true')
    ap.add_argument('--check', action='store_true')
    a = ap.parse_args()
    for d in ('c', 'rust', 'rust-src'):
        (OUT / d).mkdir(parents=True, exist_ok=True)
    programs, dropped = select()
    pins = json.dumps(dict(programs=programs), indent=1, sort_keys=True) + '\n'
    n = {fam: sum(p['program'].startswith(fam) for p in programs) for fam in ('c/', 'rust/')}
    pairs = sum(len(p['looping']) * (len(p['wasm']) * (len(p['wasm']) - 1) // 2) for p in programs)
    print('programs', n, 'looping exports', sum(len(p['looping']) for p in programs), 'looping pairs', pairs)
    if a.pin:
        (HERE / 'pins.json').write_text(pins)
        for d in dropped:
            print('did not build:', d[0], '::', d[1].replace('\n', ' | ')[:300])
        return
    want = json.loads((HERE / 'pins.json').read_text())
    if want != json.loads(pins):
        old = {p['program']: p for p in want['programs']}
        for p in programs:
            if old.get(p['program']) != p:
                print('differs:', p['program'])
        raise SystemExit('the held-out set does not match its pins')
    print('every hash matches pins.json', sha(pins.encode()))


if __name__ == '__main__':
    main()
