// Run a WASI preview 1 command module under Node's `node:wasi` (uvwasi on V8).
//
//   node --no-warnings bench/wasi_node.mjs prog.wasm config.json
//
// config: {args, env, dir, stdin, stdout, stderr, result}: file names for the three
// standard streams, the host directory that becomes the preopened directory "/",
// and where to write {status, code}.
import { WASI } from 'node:wasi';
import fs from 'node:fs';

const [, , wasmPath, cfgPath] = process.argv;
const cfg = JSON.parse(fs.readFileSync(cfgPath, 'utf8'));
const stdin = fs.openSync(cfg.stdin, 'r');
const stdout = fs.openSync(cfg.stdout, 'w');
const stderr = fs.openSync(cfg.stderr, 'w');
const wasi = new WASI({
  version: 'preview1', args: cfg.args, env: cfg.env, preopens: { '/': cfg.dir },
  stdin, stdout, stderr, returnOnExit: true,
});
let res;
try {
  const mod = await WebAssembly.compile(fs.readFileSync(wasmPath));
  const inst = await WebAssembly.instantiate(mod, wasi.getImportObject());
  const code = wasi.start(inst);
  res = { status: 'exit', code: code === undefined ? 0 : code };
} catch (e) {
  if (e instanceof WebAssembly.RuntimeError) res = { status: 'trap', code: 134, message: String(e.message) };
  else res = { status: 'error', code: 2, message: String(e && e.message || e) };
}
fs.closeSync(stdout);
fs.closeSync(stderr);
fs.writeFileSync(cfg.result, JSON.stringify(res));
