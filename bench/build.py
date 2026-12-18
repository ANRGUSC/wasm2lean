#!/usr/bin/env python3
"""Compile the benchmark corpus with several independent toolchains.

  python3 bench/build.py            # build everything, write bench/manifest.json

A *program* is one source file.  Every program is built under every
configuration of its family; a *module* is one (program, configuration) pair.
The 80/20 split is over programs (all configurations of a program stay
together), stratified by family, decided by a salted hash — see split.json.
"""
import hashlib, json, os, re, subprocess, sys
from concurrent.futures import ThreadPoolExecutor

ROOT = os.path.dirname(os.path.abspath(__file__))
SRC = os.path.join(ROOT, 'src')
OUT = os.path.join(ROOT, 'build')
TOOLS = os.path.join(os.path.dirname(ROOT), 'tools', 'node_modules')
SALT = 'wasm2lean-split-v1'
ZIG = [sys.executable, '-m', 'ziglang']

LD = ['-Wl,--no-entry', '-Wl,--export=__heap_base', '-Wl,-z,stack-size=16384', '-Wl,--initial-memory=131072']


def exports_of(path):
    out = []
    for line in open(path):
        m = re.match(r'\s*(?://|;;)\s*@export\s+(\w+)\((.*)\)', line)
        if m:
            kinds = [k.strip() for k in m.group(2).split(',') if k.strip()]
            out.append({'name': m.group(1), 'kinds': kinds})
    return out


def run(cmd, **kw):
    p = subprocess.run(cmd, capture_output=True, text=True, **kw)
    return p.returncode, (p.stdout + p.stderr).strip()


def c_cmd(cc, opt, extra, src, out, exps):
    ex = ['-Wl,--export=%s' % e['name'] for e in exps]
    return cc + [opt, '-nostdlib', '-ffreestanding'] + extra + LD + ex + ['-o', out, src]


C_CONFIGS = {
    'clang-O0': lambda s, o, e: c_cmd(['clang', '--target=wasm32'], '-O0', ['-fno-builtin'], s, o, e),
    'clang-O1': lambda s, o, e: c_cmd(['clang', '--target=wasm32'], '-O1', ['-fno-builtin'], s, o, e),
    'clang-O2': lambda s, o, e: c_cmd(['clang', '--target=wasm32'], '-O2', ['-fno-builtin'], s, o, e),
    'clang-Os-bulk': lambda s, o, e: c_cmd(['clang', '--target=wasm32'], '-Os', ['-mbulk-memory'], s, o, e),
    'zigcc-O2': lambda s, o, e: c_cmd(ZIG + ['cc', '-target', 'wasm32-freestanding'], '-O2', ['-fno-builtin'], s, o, e),
}


def build_c(prog, src, exps):
    res = {}
    for cfg, mk in C_CONFIGS.items():
        out = os.path.join(OUT, 'c', '%s__%s.wasm' % (prog, cfg))
        rc, log = run(mk(src, out, exps))
        if rc != 0 and cfg == 'clang-Os-bulk':
            rc, log = run(c_cmd(['clang', '--target=wasm32'], '-Os', ['-mbulk-memory', '-fno-builtin'], src, out, exps))
        res[cfg] = (out, rc, log)
    # binaryen applied to the unoptimised build: a second, independent optimiser
    o0 = res['clang-O0'][0]
    out = os.path.join(OUT, 'c', '%s__wopt-O3.wasm' % prog)
    if res['clang-O0'][1] == 0:
        rc, log = run([os.path.join(TOOLS, '.bin', 'wasm-opt'), '-O3', '--enable-bulk-memory', '--enable-sign-ext',
                       '--enable-multivalue', o0, '-o', out])
    else:
        rc, log = 1, 'no -O0 build'
    res['wopt-O3'] = (out, rc, log)
    return res


def build_zig(prog, src, exps):
    res = {}
    for cfg, mode in (('zig-ReleaseSmall', 'ReleaseSmall'), ('zig-ReleaseFast', 'ReleaseFast')):
        out = os.path.join(OUT, 'zig', '%s__%s.wasm' % (prog, cfg))
        cache = os.path.join(OUT, 'zig-cache')
        rc, log = run(ZIG + ['build-exe', src, '-target', 'wasm32-freestanding', '-O', mode, '-fno-entry',
                             '-rdynamic', '--export=__heap_base', '--stack', '16384', '--initial-memory=131072',
                             '--cache-dir', cache, '--global-cache-dir', cache, '-femit-bin=' + out])
        res[cfg] = (out, rc, log)
    return res


def build_as(prog, src, exps):
    res = {}
    for cfg, opt in (('asc-O0', '-O0'), ('asc-O3', '-O3')):
        out = os.path.join(OUT, 'as', '%s__%s.wasm' % (prog, cfg))
        rc, log = run([os.path.join(TOOLS, '.bin', 'asc'), src, '-o', out, '--runtime', 'stub', opt,
                       '--initialMemory', '1', '--noExportMemory' if False else '--exportTable'])
        res[cfg] = (out, rc, log)
    return res





def build_wat(prog, src, exps):
    out = os.path.join(OUT, 'wat', '%s__wat.wasm' % prog)
    rc, log = run(['node', os.path.join(ROOT, 'wat2wasm.js'), os.path.join(TOOLS, 'wabt'), src, out])
    return {'wat': (out, rc, log)}


FAMILIES = {'c': ('.c', build_c), 'zig': ('.zig', build_zig), 'as': ('.ts', build_as), 'wat': ('.wat', build_wat)}


def split_programs(progs_by_family):
    """20% of each family held out, chosen by salted hash order."""
    split = {}
    for fam, progs in progs_by_family.items():
        ranked = sorted(progs, key=lambda p: hashlib.sha256((SALT + ':' + fam + ':' + p).encode()).hexdigest())
        k = round(len(ranked) * 0.2)
        for i, p in enumerate(ranked):
            split['%s/%s' % (fam, p)] = 'heldout' if i < k else 'dev'
    return split


def main():
    jobs = []
    progs_by_family = {}
    for fam, (ext, fn) in FAMILIES.items():
        os.makedirs(os.path.join(OUT, fam), exist_ok=True)
        d = os.path.join(SRC, fam)
        for f in sorted(os.listdir(d)):
            if f.endswith(ext):
                prog = f[:-len(ext)]
                progs_by_family.setdefault(fam, []).append(prog)
                jobs.append((fam, prog, os.path.join(d, f), fn))
    split_path = os.path.join(ROOT, 'split.json')
    if os.path.exists(split_path):
        split = json.load(open(split_path))
        new = split_programs(progs_by_family)
        for k in new:
            if k not in split:
                raise SystemExit('program %s is not in the frozen split.json' % k)
    else:
        split = split_programs(progs_by_family)
        json.dump(split, open(split_path, 'w'), indent=1, sort_keys=True)

    def do(job):
        fam, prog, src, fn = job
        exps = exports_of(src)
        return fam, prog, src, exps, fn(prog, src, exps)
    modules = []
    failures = []
    with ThreadPoolExecutor(max_workers=2) as ex:
        for fam, prog, src, exps, res in ex.map(do, jobs):
            for cfg, (out, rc, log) in res.items():
                mid = '%s/%s/%s' % (fam, prog, cfg)
                if rc != 0:
                    failures.append((mid, log))
                    continue
                modules.append({'id': mid, 'family': fam, 'prog': prog, 'cfg': cfg,
                                'wasm': os.path.relpath(out, ROOT), 'src': os.path.relpath(src, ROOT),
                                'split': split['%s/%s' % (fam, prog)], 'exports': exps})
    json.dump({'modules': modules}, open(os.path.join(ROOT, 'manifest.json'), 'w'), indent=1)
    by = {}
    for m in modules:
        by.setdefault((m['split'], m['family']), []).append(m)
    for k in sorted(by):
        print('%-8s %-4s modules=%d programs=%d exports=%d' % (
            k[0], k[1], len(by[k]), len(set(m['prog'] for m in by[k])), sum(len(m['exports']) for m in by[k])))
    print('total modules', len(modules), 'build failures', len(failures))
    for mid, log in failures:
        print('BUILD FAIL', mid, '::', log[:300].replace('\n', ' | '))


if __name__ == '__main__':
    main()
