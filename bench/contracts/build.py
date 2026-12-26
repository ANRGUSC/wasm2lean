#!/usr/bin/env python3
"""Compile the shims of a contract cohort to Wasm, with the flags of the cohort's own kit (check.py, target wasm).

python3 build.py COHORT_DIR OUT_DIR [ID ...]   (COHORT_DIR holds contracts/, kit/, src/ and dev.json)"""
import json, os, pathlib, subprocess as sp, sys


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


if __name__ == '__main__':
    coh, out = pathlib.Path(sys.argv[1]).resolve(), pathlib.Path(sys.argv[2]).resolve()
    ids = sys.argv[3:] or sorted(p.name for p in (coh / 'contracts/dev').iterdir())
    for i in ids:
        try:
            build(coh, coh / 'contracts/dev' / i, out)
            print(i, (out / f'{i}.wasm').stat().st_size)
        except RuntimeError as e:
            print(i, 'FAIL', e)
