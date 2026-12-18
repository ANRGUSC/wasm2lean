#!/usr/bin/env python3
"""Run a script of steps on live instances under wasmtime (its Python embedding).

  python3 bench/live_wasmtime.py script.json

Same script and same output as bench/live_node.mjs.  The embedding is the `wasmtime`
package of PyPI, looked up in $WASMTIME_PY, then tools/wasmtime-py
(`sh tools/fetch_wasi_tools.sh` installs it there; nothing of it is committed).
"""
import json, os, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
for cand in (os.environ.get('WASMTIME_PY'), os.path.join(os.path.dirname(HERE), 'tools', 'wasmtime-py')):
    if cand and os.path.isdir(cand):
        sys.path.insert(0, cand)
        break
import wasmtime                                                     # noqa: E402
from wasmtime import Engine, Store, Module, Linker, WasiConfig, Trap, ExitTrap, WasmtimeError, Func, Global  # noqa: E402


def version():
    import importlib.metadata as im
    for d in im.distributions(path=[os.path.dirname(os.path.dirname(wasmtime.__file__))]):
        if d.metadata['Name'] == 'wasmtime':
            return d.version
    return '?'


def parse_arg(a):
    t, v = a.split(':')
    v = int(v)
    if t == 'i32':
        return v - (1 << 32) if v >= 1 << 31 else v
    if t == 'i64':
        return v - (1 << 64) if v >= 1 << 63 else v
    raise ValueError('argument type ' + t)


def show(v, ty):
    t = str(ty)
    if t == 'i32':
        return 'i32:%d' % (int(v) & 0xFFFFFFFF)
    if t == 'i64':
        return 'i64:%d' % (int(v) & 0xFFFFFFFFFFFFFFFF)
    raise ValueError('result type ' + t)


def main():
    script = json.load(open(sys.argv[1]))
    engine = Engine()
    store = Store(engine)
    linker = Linker(engine)
    linker.allow_shadowing = True
    out_file = None
    if script.get('wasi') is not None:
        cfg = WasiConfig()
        cfg.argv = script['wasi'].get('args') or ['prog']
        cfg.env = list((script['wasi'].get('env') or {}).items())
        out_file = os.path.join(tempfile.mkdtemp(prefix='live-'), 'stdout')
        cfg.stdout_file = out_file
        cfg.stderr_file = out_file + '.err'
        store.set_wasi(cfg)
        linker.define_wasi()
    insts = {}
    results = []
    for step in script['steps']:
        op = step['op']
        if op == 'module':
            module = Module.from_file(engine, step['wasm'])
            try:
                inst = linker.instantiate(store, module)
            except Trap:
                results.append('insttrap')
                continue
            except WasmtimeError:
                results.append('unlinkable')
                continue
            insts[step['name']] = inst
            if step.get('as'):
                linker.define_instance(store, step['as'], inst)
            results.append('instantiated')
        elif op in ('invoke', 'wasi_start'):
            inst = insts.get(step['inst'])
            if inst is None:
                results.append('noinstance')
                continue
            f = inst.exports(store).get('_start' if op == 'wasi_start' else step['field'])
            if not isinstance(f, Func):
                results.append('noexport')
                continue
            try:
                r = f(store, *[parse_arg(a) for a in step.get('args', [])])
            except ExitTrap as e:
                results.append('exit %d' % e.code)
                continue
            except Trap:
                results.append('trap')
                continue
            except WasmtimeError as e:
                # a host function that fails (WASI: a pointer out of bounds) unwinds the
                # instance like a trap; the embedding reports it as an error, not as a Trap
                if 'error while executing' not in str(e):
                    raise
                results.append('trap')
                continue
            if op == 'wasi_start':
                results.append('exit 0')
                continue
            tys = f.type(store).results
            vals = [] if r is None else (list(r) if isinstance(r, (list, tuple)) else [r])
            results.append(' '.join(['ok'] + [show(v, t) for v, t in zip(vals, tys)]))
        elif op == 'get':
            inst = insts.get(step['inst'])
            if inst is None:
                results.append('noinstance')
                continue
            g = inst.exports(store).get(step['field'])
            if not isinstance(g, Global):
                results.append('noexport')
                continue
            results.append('ok ' + show(g.value(store), g.type(store).content))
        else:
            raise ValueError('unknown step ' + op)
    stdout = ''
    if out_file and os.path.exists(out_file):
        stdout = open(out_file, 'rb').read().decode('latin1')
    print(json.dumps({'results': results, 'stdout': stdout, 'wasmtime_py': version()}))


if __name__ == '__main__':
    main()
