// Run a script of steps on live instances under Node (V8).
//
//   node bench/live_node.mjs script.json
//
// The script (see bench/live.py) instantiates modules and then calls exported functions
// of the *same* instances, one step after the other; a trap does not end the script.
// Prints {"results": [...], "stdout": "..."}: one outcome per step.
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { WASI } from 'node:wasi';

const script = JSON.parse(fs.readFileSync(process.argv[2], 'utf8'));
const registry = {};          // name an import refers to -> exports object
const insts = {};             // instance name -> instance
const results = [];
let wasi = null, outFile = null;
if (script.wasi) {
  outFile = path.join(fs.mkdtempSync(path.join(os.tmpdir(), 'live-')), 'stdout');
  const fd = fs.openSync(outFile, 'w');
  wasi = new WASI({ version: 'preview1', args: script.wasi.args || ['prog'], env: script.wasi.env || {},
                    stdout: fd, stderr: fd, returnOnExit: true });
  registry['wasi_snapshot_preview1'] = wasi.wasiImport;
}

function parseArg(a) {
  const [t, v] = a.split(':');
  if (t === 'i32') return Number(BigInt.asIntN(32, BigInt(v)));
  if (t === 'i64') return BigInt.asIntN(64, BigInt(v));
  throw new Error('argument type ' + t);
}
function show(v) {
  if (typeof v === 'bigint') return 'i64:' + BigInt.asUintN(64, v).toString();
  if (typeof v === 'number') return 'i32:' + (v >>> 0).toString();
  throw new Error('result of type ' + typeof v);
}
function outcome(f) {
  try {
    const r = f();
    if (r === undefined) return 'ok';
    return 'ok ' + (Array.isArray(r) ? r : [r]).map(show).join(' ');
  } catch (e) {
    if (e instanceof WebAssembly.RuntimeError || e instanceof RangeError) return 'trap';
    if (e && e.hostTrap) return 'trap';
    throw e;
  }
}
function instantiate(step) {
  const mod = new WebAssembly.Module(fs.readFileSync(step.wasm));
  const imports = {};
  for (const imp of WebAssembly.Module.imports(mod)) {
    if (!(imp.module in registry)) return 'unlinkable';
    imports[imp.module] = registry[imp.module];
  }
  let inst;
  try {
    inst = new WebAssembly.Instance(mod, imports);
  } catch (e) {
    if (e instanceof WebAssembly.LinkError) return 'unlinkable';
    if (e instanceof WebAssembly.RuntimeError || e instanceof RangeError) return 'insttrap';
    throw e;
  }
  insts[step.name] = inst;
  if (step.as) registry[step.as] = inst.exports;
  return 'instantiated';
}

for (const step of script.steps) {
  if (step.op === 'module') {
    results.push(instantiate(step));
  } else if (step.op === 'invoke') {
    const inst = insts[step.inst];
    if (!inst) { results.push('noinstance'); continue; }
    const f = inst.exports[step.field];
    if (typeof f !== 'function') { results.push('noexport'); continue; }
    results.push(outcome(() => f(...(step.args || []).map(parseArg))));
  } else if (step.op === 'get') {
    const inst = insts[step.inst];
    if (!inst) { results.push('noinstance'); continue; }
    const g = inst.exports[step.field];
    results.push(g instanceof WebAssembly.Global ? 'ok ' + show(g.value) : 'noexport');
  } else if (step.op === 'wasi_start') {
    const inst = insts[step.inst];
    if (!inst) { results.push('noinstance'); continue; }
    try {
      results.push('exit ' + wasi.start(inst));
    } catch (e) {
      if (e instanceof WebAssembly.RuntimeError || e instanceof RangeError) results.push('trap');
      else throw e;
    }
  } else {
    throw new Error('unknown step ' + step.op);
  }
}
const stdout = outFile ? fs.readFileSync(outFile).toString('latin1') : '';
process.stdout.write(JSON.stringify({ results, stdout }) + '\n');
