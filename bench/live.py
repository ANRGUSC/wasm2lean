#!/usr/bin/env python3
"""Scripts of steps on live instances: the model against Node and wasmtime.

A *script* instantiates modules and then calls exported functions of the same
instances, one step after the other.  A trap does not end the script: the next step
runs on the store the trap left, which is what WebAssembly prescribes and what a
runner that starts every test on a fresh instance never sees.

    script = {'host': 'zero' | 'trap',          what the functions of `spectest` do
              'steps': [('module', NAME, WASM[, AS]),      instantiate (and register as AS)
                        ('invoke', NAME, FIELD, [ARG...]),  ARG: 'i32:N' | 'i64:N'
                        ('get', NAME, FIELD)]}

Outcomes, one per step: `instantiated` | `insttrap` | `unlinkable`, `ok V ...` | `trap`.

  run_model(script, work, cps=False, link=False)   lean/Spec.lean (w2lspec)
  run_node(script, work), run_wasmtime(script, work)

A WASI command and the readers called after it:

  wasi_model(wasm, args, thens, work, cps=False), wasi_ref(runtime, wasm, args, thens, work)
      -> {'status': 'exit N' | 'trap', 'stdout': str, 'then': [outcome...]}

The same for a WASI program of several modules (lean/LinkMain.lean, w2llink): `mods` is
[(NAME, wasm), ...] in the order of instantiation, the last one has `_start`, and a
reader is 'NAME:EXPORT':

  wasi_link_model(mods, args, thens, work, cps=False), wasi_link_ref(runtime, mods, args, thens, work)

Nothing here is trusted; it only compares.
"""
import json, os, shutil, subprocess, sys

ROOT = os.path.dirname(os.path.abspath(__file__))
TOP = os.path.dirname(ROOT)
BIN = os.environ.get('W2L_BIN') or os.path.join(TOP, 'lean', '.lake', 'build', 'bin')      # W2L_BIN: other runners (bench/trap_mutants.py)
WASMTIME_PY = os.environ.get('WASMTIME_PY') or os.path.join(TOP, 'tools', 'wasmtime-py')

SPECTEST_FUNCS = (('print', ''), ('print_i32', '(param i32)'), ('print_i64', '(param i64)'),
                  ('print_f32', '(param f32)'), ('print_f64', '(param f64)'),
                  ('print_i32_f32', '(param i32 f32)'), ('print_f64_f64', '(param f64 f64)'))


def spectest_wat(trap=False):
    """the host module of the official test suite; with `trap`, every function traps"""
    body = ' unreachable' if trap else ''
    return ('(module\n'
            '  (global (export "global_i32") i32 (i32.const 666))\n'
            '  (global (export "global_i64") i64 (i64.const 666))\n'
            '  (global (export "global_f32") f32 (f32.const 666.6))\n'
            '  (global (export "global_f64") f64 (f64.const 666.6))\n'
            '  (table (export "table") 10 20 funcref)\n'
            '  (memory (export "memory") 1 2)\n' +
            ''.join('  (func (export "%s") %s%s)\n' % (n, p, body) for n, p in SPECTEST_FUNCS) + ')\n')


def wat2wasm(wat_text, out):
    """compile with the wabt of tools/node_modules (as bench/build.py does)"""
    wat = out[:-5] + '.wat'
    open(wat, 'w').write(wat_text)
    p = subprocess.run(['node', os.path.join(ROOT, 'wat2wasm.js'), os.path.join(TOP, 'tools', 'node_modules', 'wabt'), wat, out],
                       capture_output=True, text=True)
    if p.returncode != 0:
        raise RuntimeError('wat2wasm %s: %s' % (wat, p.stderr[:400]))
    return out


def hexname(s):
    return s.encode('utf8').hex() or '-'


def spectest_module(work, trap):
    path = os.path.join(work, 'spectest_trap.wasm' if trap else 'spectest.wasm')
    if not os.path.exists(path):
        wat2wasm(spectest_wat(trap), path)
    return path


def run_model(script, work, cps=False, link=False, timeout=300):
    """the script on the reference semantics; `link`: on the linking semantics, where
    `spectest` is a module like the others"""
    lines, where = [], []
    slots = {}
    if link:
        lines += ['module 0 %s' % spectest_module(work, script.get('host') == 'trap'), 'register %s 0' % hexname('spectest')]
    elif script.get('host') == 'trap':
        lines.append('host trap')
    for st in script['steps']:
        if st[0] == 'module':
            slots[st[1]] = len(slots) + 1
            where.append(len(lines))
            lines.append('module %d %s' % (slots[st[1]], st[2]))
            if len(st) > 3 and st[3]:
                lines.append('register %s %d' % (hexname(st[3]), slots[st[1]]))
        elif st[0] == 'invoke':
            where.append(len(lines))
            lines.append('invoke %d %s %s' % (slots.get(st[1], 999), hexname(st[2]), ' '.join(st[3])))
        elif st[0] == 'get':
            where.append(len(lines))
            lines.append('get %d %s' % (slots.get(st[1], 999), hexname(st[2])))
        else:
            raise ValueError(st[0])
    path = os.path.join(work, 'model%s%s.txt' % ('-link' if link else '', '-cps' if cps else ''))
    open(path, 'w').write('\n'.join(lines) + '\n')
    p = subprocess.run([os.path.join(BIN, 'w2lspec')] + (['--cps'] if cps else []) + (['--link'] if link else []) + [path],
                       capture_output=True, text=True, timeout=timeout)
    out = p.stdout.split('\n')
    res = []
    for i in where:
        g = out[i] if i < len(out) else 'missing'
        w = g.split(' ')[0]
        res.append(w if w in ('instantiated', 'insttrap', 'unlinkable', 'nolink') else g.strip())
    return res


def ref_script(script, work, wasi=None):
    steps = []
    if wasi is None:
        steps.append({'op': 'module', 'name': '$spectest', 'wasm': spectest_module(work, script.get('host') == 'trap'), 'as': 'spectest'})
    for st in script['steps']:
        if st[0] == 'module':
            steps.append({'op': 'module', 'name': st[1], 'wasm': st[2], 'as': st[3] if len(st) > 3 else None})
        elif st[0] == 'invoke':
            steps.append({'op': 'invoke', 'inst': st[1], 'field': st[2], 'args': st[3]})
        elif st[0] == 'get':
            steps.append({'op': 'get', 'inst': st[1], 'field': st[2]})
        elif st[0] == 'wasi_start':
            steps.append({'op': 'wasi_start', 'inst': st[1]})
    return {'steps': steps, 'wasi': wasi}


def have(runtime):
    if runtime == 'node':
        return shutil.which('node') is not None
    return os.path.isdir(WASMTIME_PY)


def run_ref(runtime, script, work, wasi=None, timeout=300):
    """(outcomes, stdout) under 'node' or 'wasmtime'"""
    js = ref_script(script, work, wasi)
    path = os.path.join(work, 'ref-%s.json' % runtime)
    json.dump(js, open(path, 'w'))
    if runtime == 'node':
        cmd = ['node', '--no-warnings', os.path.join(ROOT, 'live_node.mjs'), path]
        env = None
    else:
        cmd = [sys.executable, os.path.join(ROOT, 'live_wasmtime.py'), path]
        env = dict(os.environ, WASMTIME_PY=WASMTIME_PY)
    p = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout, env=env)
    if p.returncode != 0:
        raise RuntimeError('%s driver failed: %s' % (runtime, p.stderr[-600:]))
    d = json.loads(p.stdout)
    skip = 0 if wasi is not None else 1          # the spectest module is not a step of the script
    return d['results'][skip:], d.get('stdout', '')


def run_node(script, work):
    return run_ref('node', script, work)[0]


def run_wasmtime(script, work):
    return run_ref('wasmtime', script, work)[0]


def wasi_model(wasm, args, thens, work, cps=False, strict=False, base=False, timeout=300):
    rep = os.path.join(work, 'report%s.json' % ('-cps' if cps else ''))
    cmd = [os.path.join(BIN, 'w2lwasi'), '--report', rep, '--argv0', 'prog']
    for t in thens:
        cmd += ['--then', t]
    cmd += (['--cps'] if cps else []) + (['--strict'] if strict else []) + (['--base'] if base else []) + [wasm] + list(args)
    p = subprocess.run(cmd, capture_output=True, timeout=timeout)
    r = json.load(open(rep))
    status = 'trap' if r['status'] == 'trap' else ('exit %d' % r['code'] if r['status'] == 'exit' else r['status'])
    return {'status': status, 'stdout': p.stdout.decode('latin1'), 'then': r.get('then', [])}


def wasi_ref(runtime, wasm, args, thens, work):
    script = {'steps': [('module', 'P', wasm), ('wasi_start', 'P')] + [('invoke', 'P', t, []) for t in thens]}
    res, out = run_ref(runtime, script, work, wasi={'args': ['prog'] + list(args)})
    return {'status': res[1], 'stdout': out, 'then': res[2:]}


def wasi_link_model(mods, args, thens, work, cps=False, strict=False, base=False, timeout=300):
    rep = os.path.join(work, 'linkreport%s%s.json' % ('-cps' if cps else '', '-strict' if strict else ''))
    cmd = [os.path.join(BIN, 'w2llink'), '--report', rep, '--argv0', 'prog']
    for t in thens:
        cmd += ['--then', t]
    cmd += (['--cps'] if cps else []) + (['--strict'] if strict else []) + (['--base'] if base else [])
    cmd += ['%s=%s' % (n, w) for n, w in mods] + ['--wasi', '--'] + list(args)
    p = subprocess.run(cmd, capture_output=True, timeout=timeout)
    if not os.path.exists(rep):
        return {'status': 'no report: ' + (p.stdout + p.stderr).decode('latin1')[-300:], 'stdout': '', 'then': []}
    r = json.load(open(rep))
    status = 'trap' if r['status'] == 'trap' else ('exit %d' % r['code'] if r['status'] == 'exit' else r['status'])
    return {'status': status, 'stdout': p.stdout.decode('latin1'), 'then': r.get('then', [])}


def wasi_link_ref(runtime, mods, args, thens, work):
    steps = [('module', n, w, n) for n, w in mods] + [('wasi_start', mods[-1][0])]
    steps += [('invoke', t.split(':')[0], t.split(':')[1], []) for t in thens]
    res, out = run_ref(runtime, {'steps': steps}, work, wasi={'args': ['prog'] + list(args)})
    k = len(mods)
    if res[:k] != ['instantiated'] * k:
        return {'status': 'instantiation: ' + ' '.join(res[:k]), 'stdout': out, 'then': res[k + 1:]}
    return {'status': res[k], 'stdout': out, 'then': res[k + 1:]}


def have_link():
    return os.path.exists(os.path.join(BIN, 'w2llink'))
