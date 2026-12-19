#!/usr/bin/env python3
"""Build the track of programs made of several modules.

  python3 bench/tracks/multi/build.py

A program is a directory bench/tracks/multi/src/<family>/<program>/ with

  <i>_<name>.{wat,c,rs}    its modules in the order of instantiation; module <i> is
                           registered under <name>, the last one is the main module
  cases.json               the test cases

Families:

  wat    hand-written modules: every kind of import (functions, memories, tables,
         globals), start functions, segments written into imported memories and tables,
         calls through shared tables in both directions, re-entrancy, traps.
  c      C modules that share one memory and one function table (those of 0_env.wat),
         linked without libc, each with its own region of the memory
         (--global-base=65536*i, stack inside the region) and of the table (--table-base).
  rust   Rust crates, `#![no_std]`: `// @build own` has its own memory, `// @build shared`
         imports the memory and table of 0_env.wat like the C modules.
  wasi   WASI commands made of several modules: the main module has `_start` and
         imports wasi_snapshot_preview1 and the other modules (`// @build wasi`: built
         against wasi-libc or Rust's std; `// @build own`: without libc, own memory).

A case of the first three families is `{name, export, args}`: an exported function of the
main module is called on a freshly instantiated program, and its results or its trap
are compared.  Arguments and results are integers (`i32:N`, `i64:N`, unsigned).  A case
of the `wasi` family is as in the WASI track: `{name, args, env, stdin, files}`.

Programs with a compiler are built under two configurations (O2, Os), every module of
a program with the same one.  The split (bench/splits/multi.json) is over programs, 20%
of every family held out; it was frozen when the programs had only been built and run
under Node and wasmtime, before any of them ran on the linking semantics of
lean/Wasm2Lean/Link.lean (one exception, which is a dev program: c_sort_callback ran once
on the model when the C build recipe was tried).  Binaries go to bench/build/multi/ and are not committed.
"""
import hashlib, json, os, re, shutil, sys
from concurrent.futures import ThreadPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
BENCH = os.path.dirname(os.path.dirname(HERE))
TOP = os.path.dirname(BENCH)
sys.path.insert(0, BENCH)
import track            # noqa: E402
import build as B       # noqa: E402

SRC = os.path.join(HERE, 'src')
OUT = os.path.join(BENCH, 'build', 'multi')
FAMILIES = ('wat', 'c', 'rust', 'wasi')
WAT2WASM = shutil.which('wat2wasm') or 'wat2wasm'


def wasi_sdk():
    for d in (os.environ.get('WASI_SDK'), os.path.join(TOP, 'tools', 'wasi-sdk'), '/home/user/dl/wasi-sdk'):
        if d and os.path.exists(os.path.join(d, 'bin', 'clang')):
            return d
    raise SystemExit('wasi-sdk not found: run tools/fetch_wasi_tools.sh or set WASI_SDK')


def directive(path):
    m = re.match(r'\s*//\s*@build\s+(\w+)', open(path).readline())
    return m.group(1) if m else None


def shared_ld(i):
    """linker options of module i of a program whose modules share the memory and table of module 0"""
    return ['--import-memory', '--import-table', '--global-base=%d' % (65536 * i), '--table-base=%d' % (1 + 16 * (i - 1)),
            '-zstack-size=8192']


def compile_module(fam, i, path, out, cfg):
    ext = os.path.splitext(path)[1]
    kind = directive(path) or ('shared' if fam in ('c', 'rust') else 'own')
    if ext == '.wat':
        return B.run([WAT2WASM, path, '-o', out])
    opt = '-O2' if cfg == 'O2' else '-Os'
    if ext == '.c':
        if kind == 'wasi':
            return B.run([os.path.join(wasi_sdk(), 'bin', 'clang'), opt, '-Wl,--strip-all', path, '-o', out])
        ld = ['--no-entry', '--strip-all'] + (shared_ld(i) if kind == 'shared' else ['-zstack-size=8192'])
        return B.run(['clang', '--target=wasm32', opt, '-nostdlib', '-fno-builtin'] + ['-Wl,' + x for x in ld] + [path, '-o', out])
    if ext == '.rs':
        lvl = ['-C', 'opt-level=3'] if cfg == 'O2' else ['-C', 'opt-level=s']
        base = ['rustc', '--edition', '2021', '-C', 'strip=symbols', '-C', 'panic=abort', '-C', 'codegen-units=1',
                '--crate-name', re.sub(r'^\d+_', '', os.path.basename(path)[:-3])] + lvl
        if kind == 'wasi':
            return B.run(base + ['--target', 'wasm32-wasip1', path, '-o', out])
        ld = []
        if kind == 'shared':
            # rustc puts the stack first (at address 0) by default: two crates in one memory would share it
            for x in shared_ld(i) + ['--no-stack-first']:
                ld += ['-C', 'link-arg=' + x]
        return B.run(base + ['--target', 'wasm32-unknown-unknown', '--crate-type', 'cdylib'] + ld + [path, '-o', out])
    raise SystemExit('unknown source ' + path)


def programs():
    out = []
    for fam in FAMILIES:
        d = os.path.join(SRC, fam)
        for prog in sorted(os.listdir(d)):
            pd = os.path.join(d, prog)
            files = sorted(f for f in os.listdir(pd) if re.match(r'\d+_\w+\.(wat|c|rs)$', f))
            h = hashlib.sha256()
            for f in files + ['cases.json']:
                h.update(f.encode() + b'\0' + open(os.path.join(pd, f), 'rb').read() + b'\0')
            out.append({'family': fam, 'prog': prog, 'dir': pd, 'files': files, 'sha': h.hexdigest(),
                        'cfgs': ['O2', 'Os'] if any(not f.endswith('.wat') for f in files) else ['wat']})
    return out


def main():
    progs = programs()
    names = [p['prog'] for p in progs]
    assert len(set(names)) == len(names)
    sources = {p['prog']: p['sha'] for p in progs}
    strata = {p['prog']: p['family'] for p in progs}
    if '--no-freeze' in sys.argv:
        split = track.decide('multi', {f: [p for p in strata if strata[p] == f] for f in FAMILIES})
    else:
        split = track.freeze('multi', sources, strata,
                             note='programs of several modules with their test cases; frozen after building them and '
                                  'running them under Node and wasmtime only, before any of them ran on the linking '
                                  'semantics (one exception, a dev program: c_sort_callback ran once on the model when '
                                  'the C build recipe was tried); the hash of an entry covers every source file of the '
                                  'program and its cases')
    jobs = [(p, cfg) for p in progs for cfg in p['cfgs']]

    def do(job):
        p, cfg = job
        od = os.path.join(OUT, p['prog'], cfg)
        os.makedirs(od, exist_ok=True)
        mods, fails = [], []
        for i, f in enumerate(p['files']):
            name = re.sub(r'^\d+_', '', os.path.splitext(f)[0])
            out = os.path.join(od, os.path.splitext(f)[0] + '.wasm')
            rc, log = compile_module(p['family'], i, os.path.join(p['dir'], f), out, cfg)
            if rc != 0:
                fails.append((f, log))
            else:
                mods.append({'name': name, 'wasm': os.path.relpath(out, BENCH), 'src': os.path.relpath(os.path.join(p['dir'], f), BENCH),
                             'bytes': os.path.getsize(out)})
        return p, cfg, mods, fails
    entries, failures = [], []
    with ThreadPoolExecutor(max_workers=3) as ex:
        for p, cfg, mods, fails in ex.map(do, jobs):
            for f, log in fails:
                failures.append(('%s/%s/%s' % (p['prog'], cfg, f), log))
            if fails:
                continue
            ncases = len(json.load(open(os.path.join(p['dir'], 'cases.json'))))
            entries.append({'id': 'multi/%s/%s' % (p['prog'], cfg), 'family': p['family'], 'prog': p['prog'], 'cfg': cfg,
                            'mode': 'wasi' if p['family'] == 'wasi' else 'invoke', 'modules': mods,
                            'cases_file': os.path.relpath(os.path.join(p['dir'], 'cases.json'), BENCH),
                            'split': split[p['prog']], 'ncases': ncases, 'exports': []})
    by = {}
    for e in entries:
        by.setdefault((e['split'], e['family']), []).append(e)
    for k in sorted(by):
        print('%-8s %-5s builds=%d programs=%d modules=%d items=%d' % (
            k[0], k[1], len(by[k]), len(set(e['prog'] for e in by[k])), sum(len(e['modules']) for e in by[k]),
            sum(e['ncases'] for e in by[k])))
    print('total builds', len(entries), 'programs', len(set(e['prog'] for e in entries)),
          'modules', sum(len(e['modules']) for e in entries), 'items', sum(e['ncases'] for e in entries),
          'build failures', len(failures))
    for mid, log in failures:
        print('BUILD FAIL', mid, '::', log[:1500].replace('\n', ' | '))
    if failures:
        raise SystemExit(1)
    doc = {'track': 'multi', 'modules': entries}
    if '--no-freeze' not in sys.argv:
        json.dump(doc, open(track.manifest_path('multi'), 'w'), indent=1)
    else:
        json.dump(doc, open(os.path.join(OUT, 'manifest-nofreeze.json'), 'w'), indent=1)


if __name__ == '__main__':
    main()
