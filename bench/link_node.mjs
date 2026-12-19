// Run a program of several modules under Node (V8), for bench/link.py.
//
//   node --no-warnings bench/link_node.mjs spec.json
//
// spec: {modules: [{name, wasm}], mode: 'invoke' | 'wasi', ...}.  The modules are instantiated in
// order; an import whose module name is a registered name is bound to that instance's export.
//   invoke: {cases: [{export, args}], result}: every case on a fresh instantiation; an argument is
//           `i32:N` or `i64:N`; writes [{kind: 'ok', vals} | {kind: 'trap'} | {kind: 'error', message}].
//   wasi:   {args, env, dir, stdin, stdout, stderr, result} as bench/wasi_node.mjs; `_start` of the
//           last module is run and wasi_snapshot_preview1 is given to every module that imports it.
import { WASI } from 'node:wasi';
import fs from 'node:fs';

const spec = JSON.parse(fs.readFileSync(process.argv[2], 'utf8'));
const compiled = spec.modules.map(m => ({ name: m.name, mod: new WebAssembly.Module(fs.readFileSync(m.wasm)) }));

function instantiate(extra) {
  const reg = { ...extra };
  let last;
  for (const { name, mod } of compiled) {
    const imports = {};
    for (const im of WebAssembly.Module.imports(mod)) {
      if (!(im.module in reg)) throw new WebAssembly.LinkError('no module ' + im.module);
      imports[im.module] = reg[im.module];
    }
    last = new WebAssembly.Instance(mod, imports);
    reg[name] = last.exports;
  }
  return last;
}

const show = v => typeof v === 'bigint' ? 'i64:' + BigInt.asUintN(64, v) : 'i32:' + (v >>> 0);
function arg(a) {
  const [t, n] = a.split(':');
  return t === 'i64' ? BigInt.asIntN(64, BigInt(n)) : Number(BigInt.asIntN(32, BigInt(n)));
}
const failure = e => (e instanceof WebAssembly.RuntimeError || e instanceof RangeError)
  ? { kind: 'trap', message: String(e.message) }
  : { kind: 'error', message: (e && e.constructor && e.constructor.name) + ': ' + String(e && e.message || e) };

if (spec.mode === 'invoke') {
  const out = [];
  for (const c of spec.cases) {
    try {
      const inst = instantiate({});
      const r = inst.exports[c.export](...c.args.map(arg));
      out.push({ kind: 'ok', vals: r === undefined ? [] : Array.isArray(r) ? r.map(show) : [show(r)] });
    } catch (e) {
      out.push(failure(e));
    }
  }
  fs.writeFileSync(spec.result, JSON.stringify(out));
} else {
  const stdin = fs.openSync(spec.stdin, 'r');
  const stdout = fs.openSync(spec.stdout, 'w');
  const stderr = fs.openSync(spec.stderr, 'w');
  const wasi = new WASI({
    version: 'preview1', args: spec.args, env: spec.env, preopens: { '/': spec.dir },
    stdin, stdout, stderr, returnOnExit: true,
  });
  let res;
  try {
    const inst = instantiate(wasi.getImportObject());
    const code = wasi.start(inst);
    res = { status: 'exit', code: code === undefined ? 0 : code };
  } catch (e) {
    const f = failure(e);
    res = f.kind === 'trap' ? { status: 'trap', code: 134, message: f.message } : { status: 'error', code: 2, message: f.message };
  }
  fs.closeSync(stdout);
  fs.closeSync(stderr);
  fs.writeFileSync(spec.result, JSON.stringify(res));
}
