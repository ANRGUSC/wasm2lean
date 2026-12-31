#!/usr/bin/env python3
"""Compile the shims of a contract cohort to Wasm, with the flags of the cohort's own kit (check.py, target wasm).

python3 build.py COHORT_DIR OUT_DIR [ID ...]   (COHORT_DIR holds contracts/, kit/, src/ and dev.json; CC2LEAN_SRC names the sources if they lie elsewhere)
python3 build.py --write FILE COHORT_DIR OUT_DIR   builds, and writes sizes, SHA-256 and the versions of the compilers to FILE
python3 build.py --check FILE COHORT_DIR OUT_DIR [ID ...]   builds, and fails if a module is not the one in FILE

`wasm-dev-modules.json` is such a file for the development functions."""
import argparse, hashlib, json, os, pathlib, subprocess as sp, sys


def run(c):
    r = sp.run([str(x) for x in c], capture_output=True, text=True)
    if r.returncode:
        raise RuntimeError(' '.join(map(str, c))[:200] + '\n' + (r.stdout + r.stderr)[-2000:])
    return r.stdout


def build(coh, d, out):
    k = coh / 'kit'
    src = pathlib.Path(os.environ.get('CC2LEAN_SRC', coh / 'src'))
    c = json.loads((d / 'contract.json').read_text())
    i = c['id']
    man = {f['id']: f for s in ('dev.json', 'heldout.json') if (coh / s).exists()
           for f in json.loads((coh / s).read_text())['functions']}
    f = man[i]
    tmp = out / 'obj' / i
    tmp.mkdir(parents=True, exist_ok=True)
    if (d / 'shim.rs').exists():
        lib = tmp / 'shim.a'
        run(['rustc', '--edition=2021', '--crate-type=staticlib', '-Cpanic=abort', '-Copt-level=s', '--target',
             'wasm32-unknown-unknown', '-Awarnings', d / 'shim.rs', '-o', lib])
        objs = [lib]
    else:
        rd = run(['clang', '-print-resource-dir']).strip() + '/include'
        inc = ['-I' + str(d / x[2:] if x.startswith('@/') else (src / f['project'] / x).resolve()) for x in c.get('include', [])]
        base = ['-std=gnu11', '-ffreestanding', '-nostdinc', '-isystem', k / 'support/include', '-isystem', rd, '-DNDEBUG',
                *['-D' + x for x in c.get('defines', [])], *inc, '-w']
        objs = []
        for s, o in ((d / 'shim.c', tmp / 'shim.o'), (k / 'support/support.c', tmp / 'support.o')):
            run(['clang', '-Os', '-fno-builtin', '--target=wasm32', *base, '-c', s, '-o', o])
            objs.append(o)
        lib = tmp / 'rt.a'
        rs = tmp / 'rt.rs'
        rs.write_text('#![no_std]\n#[panic_handler] fn p(_:&core::panic::PanicInfo)->!{loop{}}\n')
        run(['rustc', '--edition=2021', '--crate-type=staticlib', '-Cpanic=abort', '-Copt-level=s', '--target',
             'wasm32-unknown-unknown', rs, '-o', lib])     # compiler runtime (wide arithmetic, soft float)
        objs.append(lib)
    run(['wasm-ld', '--no-entry', '--gc-sections', '--strip-debug', '--export=cc2lean_' + i, '--export=__heap_base',
         *objs, '-o', out / f'{i}.wasm'])


def versions():
    first = lambda *c: run(c).splitlines()[0].strip()
    return {'clang': first('clang', '--version'), 'wasm-ld': first('wasm-ld', '--version'), 'rustc': first('rustc', '--version')}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('cohort'); ap.add_argument('out'); ap.add_argument('ids', nargs='*')
    g = ap.add_mutually_exclusive_group()
    g.add_argument('--write', metavar='FILE'); g.add_argument('--check', metavar='FILE')
    a = ap.parse_args()
    coh, out = pathlib.Path(a.cohort).resolve(), pathlib.Path(a.out).resolve()
    if a.write and a.ids:
        ap.error('--write needs all functions')
    want = json.loads(pathlib.Path(a.check).read_text()) if a.check else None
    got, bad = {}, []
    for i in a.ids or sorted(p.name for p in (coh / 'contracts/dev').iterdir()):
        try:
            build(coh, coh / 'contracts/dev' / i, out)
        except RuntimeError as e:
            print(i, 'FAIL', e)
            bad.append(i)
            continue
        b = (out / f'{i}.wasm').read_bytes()
        got[i] = {'bytes': len(b), 'sha256': hashlib.sha256(b).hexdigest()}
        same = '' if not want else 'as in the manifest' if want['modules'].get(i) == got[i] else 'DIFFERS from the manifest'
        if same.startswith('DIFFERS'):
            bad.append(i)
        print(i, len(b), same)
    if want and bad and versions() != want['tools']:
        print('the compilers are not those of the manifest:', versions())
    if a.write and not bad:
        pathlib.Path(a.write).write_text(json.dumps({'tools': versions(), 'modules': got}, indent=1) + '\n')
    return 1 if bad else 0


if __name__ == '__main__':
    sys.exit(main())
