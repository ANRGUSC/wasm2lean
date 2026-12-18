#!/usr/bin/env python3
"""Linked programs from the fuzzer: every random module of bench/fuzz.py as the middle
of a program of three modules.

  python3 bench/fuzz_link.py N [first_seed]   -> bench/build/fuzz-link/, bench/fuzz_link_manifest.json
  python3 bench/link.py run  --manifest bench/fuzz_link_manifest.json          (differential)
  python3 bench/link.py eval --manifest bench/fuzz_link_manifest.json --name NAME   (with certificates)

  fuzzing-support   defines the functions the random module imports (binaryen's fuzzer
                    imports logging functions and a few others; here they are functions
                    of another instance that do nothing and return zero)
  a                 the random module, unchanged (bench/build/fuzz/fuzzNNNN.wasm)
  main              imports every exported function of `a` and exports a wrapper of each
                    one; floats cross the wrapper's own boundary as their bits, so NaN
                    payloads reach `a` unchanged and results are compared bit for bit

So every call of the program crosses two instance boundaries with random signatures
(i32, i64, f32, f64, several results), and the random module's memory, globals and
table live in an instance that is not the one called.  Used for hardening only, like
bench/fuzz.py; not part of a split.
"""
import json, os, random, shutil, subprocess, sys
ROOT = os.path.dirname(os.path.abspath(__file__))
TOP = os.path.dirname(ROOT)
sys.path.insert(0, TOP)
from wasm2lean import wasmparse   # noqa: E402

OUT = os.path.join(ROOT, 'build', 'fuzz-link')
INT = {'i32': 'i32', 'i64': 'i64', 'f32': 'i32', 'f64': 'i64'}
TO_INT = {'f32': 'i32.reinterpret_f32', 'f64': 'i64.reinterpret_f64'}
FROM_INT = {'f32': 'f32.reinterpret_i32', 'f64': 'f64.reinterpret_i64'}
ZERO = {'i32': '(i32.const 0)', 'i64': '(i64.const 0)', 'f32': '(f32.const 0)', 'f64': '(f64.const 0)'}


def wat2wasm(wat, wasm):
    exe = shutil.which('wat2wasm')
    if exe:
        subprocess.run([exe, wat, '-o', wasm], check=True, capture_output=True)
    else:
        subprocess.run(['node', os.path.join(ROOT, 'wat2wasm.js'), os.path.join(TOP, 'tools', 'node_modules', 'wabt'), wat, wasm],
                       check=True, capture_output=True)


def q(name):
    return '"' + ''.join(chr(b) if 32 <= b < 127 and b not in (34, 92) else '\\%02x' % b for b in name) + '"'


def sig(ps, rs):
    return ''.join(' (param %s)' % t for t in ps) + ''.join(' (result %s)' % t for t in rs)


def support(m):
    """a module that defines every function `m` imports from one module name"""
    by = {}
    for (mn, fn, d) in m.imports:
        if d[0] != 'func':
            return None
        by.setdefault(mn, []).append((fn, m.types[d[1]]))
    if len(by) > 1:
        return None
    L = ['(module']
    for mn, fs in by.items():
        for fn, (ps, rs) in fs:
            L.append('  (func (export %s)%s %s)' % (q(fn), sig(ps, rs), ' '.join(ZERO[t] for t in rs)))
    L.append(')')
    return (next(iter(by)) if by else b'fuzzing-support'), '\n'.join(L) + '\n'


def wrapper(m):
    """the main module: a wrapper per exported function of `m`, floats as bits"""
    L, exps = ['(module'], []
    funcs = [(n, m.func_type(i)) for (n, k, i) in m.exports if k == 0]
    for j, (n, (ps, rs)) in enumerate(funcs):
        L.append('  (import "a" %s (func $i%d%s))' % (q(n), j, sig(ps, rs)))
    for j, (n, (ps, rs)) in enumerate(funcs):
        body = []
        for x, t in enumerate(ps):
            body.append('(local.get %d)' % x + (' (%s)' % FROM_INT[t] if t in FROM_INT else ''))
        body.append('(call $i%d)' % j)
        base = len(ps)
        for x in reversed(range(len(rs))):
            body.append('(local.set %d)' % (base + x))
        for x, t in enumerate(rs):
            body.append('(local.get %d)' % (base + x) + (' (%s)' % TO_INT[t] if t in TO_INT else ''))
        L.append('  (func (export %s)%s%s\n    %s)' % (
            q(n), sig([INT[t] for t in ps], [INT[t] for t in rs]), ''.join(' (local %s)' % t for t in rs), ' '.join(body)))
        exps.append((n.decode('utf8', 'replace'), [INT[t] for t in ps]))
    L.append(')')
    return '\n'.join(L) + '\n', exps


SPECIAL = {'i32': [0, 1, 2, 0x7fffffff, 0x80000000, 0xffffffff, 0x7fc00000, 0x7f800001, 0xff800000, 0x3f800000, 0x80000001],
           'i64': [0, 1, 0x7fffffffffffffff, 0x8000000000000000, 0xffffffffffffffff, 0x7ff8000000000000, 0x7ff0000000000001,
                   0xfff0000000000000, 0x3ff0000000000000, 0x8000000000000001]}


def value(rnd, t):
    if rnd.random() < 0.5:
        return rnd.choice(SPECIAL[t])
    return rnd.getrandbits(32 if t == 'i32' else 64)


def main():
    n = int(sys.argv[1])
    first = int(sys.argv[2]) if len(sys.argv) > 2 else 0
    entries, skipped = [], 0
    for seed in range(first, first + n):
        src = os.path.join(ROOT, 'build', 'fuzz', 'fuzz%04d.wasm' % seed)
        if not os.path.exists(src):
            raise SystemExit('missing %s: run bench/fuzz.py first' % src)
        m = wasmparse.parse(open(src, 'rb').read())
        sup = support(m)
        wrap, exps = wrapper(m)
        if sup is None or not exps:
            skipped += 1
            continue
        d = os.path.join(OUT, 'fuzz%04d' % seed)
        os.makedirs(d, exist_ok=True)
        open(os.path.join(d, '0_support.wat'), 'w').write(sup[1])
        open(os.path.join(d, '2_main.wat'), 'w').write(wrap)
        wat2wasm(os.path.join(d, '0_support.wat'), os.path.join(d, '0_support.wasm'))
        wat2wasm(os.path.join(d, '2_main.wat'), os.path.join(d, '2_main.wasm'))
        shutil.copyfile(src, os.path.join(d, '1_a.wasm'))
        rnd = random.Random(7919 * seed + 1)
        cases = []
        for name, kinds in exps:
            for v in range(3):
                cases.append({'name': '%s#%d' % (name, v), 'export': name, 'args': ['%s:%d' % (t, value(rnd, t)) for t in kinds]})
        json.dump(cases, open(os.path.join(d, 'cases.json'), 'w'))
        entries.append({'id': 'fuzzlink/fuzz%04d/ttf' % seed, 'family': 'fuzz', 'prog': 'fuzz%04d' % seed, 'cfg': 'ttf', 'mode': 'invoke',
                        'split': 'fuzz', 'ncases': len(cases), 'exports': [],
                        'cases_file': os.path.relpath(os.path.join(d, 'cases.json'), ROOT),
                        'modules': [{'name': sup[0].decode('utf8', 'replace'), 'wasm': os.path.relpath(os.path.join(d, '0_support.wasm'), ROOT)},
                                    {'name': 'a', 'wasm': os.path.relpath(os.path.join(d, '1_a.wasm'), ROOT)},
                                    {'name': 'main', 'wasm': os.path.relpath(os.path.join(d, '2_main.wasm'), ROOT)}]})
    json.dump({'track': 'fuzz-link', 'modules': entries}, open(os.path.join(ROOT, 'fuzz_link_manifest.json'), 'w'), indent=1)
    print('programs %d (skipped %d), cases %d' % (len(entries), skipped, sum(e['ncases'] for e in entries)))


if __name__ == '__main__':
    main()
