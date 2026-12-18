// Differential-test oracle: runs a module in V8 on generated vectors.
//   node harness.mjs module.wasm plan.json vectors.txt expected.txt
// plan.json: { seed, n, exports: [{name, params:[ty], results:[ty], kinds:[kind]}] }
// Vector line (shared with the Lean runner):  name|i32:N i64:N ...|addr:hex addr:hex
import fs from 'node:fs';

const [, , wasmPath, planPath, vecPath, expPath] = process.argv;
const bytes = fs.readFileSync(wasmPath);
const plan = JSON.parse(fs.readFileSync(planPath, 'utf8'));
const mod = new WebAssembly.Module(bytes);

function mulberry32(a) {
  return function () {
    a |= 0; a = (a + 0x6D2B79F5) | 0;
    let t = Math.imul(a ^ (a >>> 15), 1 | a);
    t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
    return ((t ^ (t >>> 14)) >>> 0);
  };
}

function makeImports() {
  const imports = {};
  for (const imp of WebAssembly.Module.imports(mod)) {
    imports[imp.module] ??= {};
    if (imp.kind === 'function') {
      if (plan.host === 'zero') {
        const sig = (plan.imports || []).find(x => x.module === imp.module && x.name === imp.name);
        const rs = sig ? sig.results : [];
        const z = t => (t === 'i64' ? 0n : 0);
        imports[imp.module][imp.name] = () => (rs.length === 0 ? undefined : rs.length === 1 ? z(rs[0]) : rs.map(z));
      } else {
        imports[imp.module][imp.name] = () => { throw new WebAssembly.RuntimeError('host import called'); };
      }
    } else if (imp.kind === 'memory') {
      imports[imp.module][imp.name] = new WebAssembly.Memory({ initial: 2 });
    } else if (imp.kind === 'global') {
      const g = (plan.import_globals || []).find(x => x.module === imp.module && x.name === imp.name);
      const ty = g ? g.type : 'i32';
      imports[imp.module][imp.name] = new WebAssembly.Global({ value: ty, mutable: g ? g.mutable : false }, ty === 'i64' ? 0n : 0);
    } else if (imp.kind === 'table') {
      imports[imp.module][imp.name] = new WebAssembly.Table({ initial: 0, element: 'anyfunc' });
    }
  }
  return imports;
}

function instantiate() { return new WebAssembly.Instance(mod, makeImports()); }

function memOf(inst) {
  for (const e of WebAssembly.Module.exports(mod)) if (e.kind === 'memory') return inst.exports[e.name];
  return null;
}

function fnv32(u8) {
  let h = 2166136261 | 0;
  for (let i = 0; i < u8.length; i++) { h ^= u8[i]; h = Math.imul(h, 16777619); }
  return h >>> 0;
}

const probe = instantiate();
let scratch = 32768;
if (probe.exports.__heap_base instanceof WebAssembly.Global) {
  scratch = (Number(probe.exports.__heap_base.value) + 15) & ~15;
}

const EDGE32 = [0, 1, 2, 3, 7, 31, 32, 255, 256, 0x7fff, 0x8000, 0xffff, 0x7fffffff, 0x80000000, 0xffffffff, 0xfffffffe];
const EDGE64 = [0n, 1n, 2n, 63n, 64n, 0xffffffffn, 0x100000000n, 0x7fffffffffffffffn, 0x8000000000000000n, 0xffffffffffffffffn];

function hex(u8) { return Array.from(u8, b => b.toString(16).padStart(2, '0')).join(''); }

function genVector(exp, rnd) {
  const args = [];
  const writes = [];
  let cursor = scratch;
  let lastLen = 0;
  for (let i = 0; i < exp.params.length; i++) {
    const ty = exp.params[i];
    const kind = (exp.kinds && exp.kinds[i]) || ty;
    let v;
    if (kind === 'i32') {
      v = (rnd() % 3 === 0) ? EDGE32[rnd() % EDGE32.length] : rnd();
    } else if (kind === 'i64') {
      v = (rnd() % 3 === 0) ? EDGE64[rnd() % EDGE64.length] : ((BigInt(rnd()) << 32n) | BigInt(rnd()));
    } else if (kind[0] === 'u') {            // uN: uniform 0..N
      v = rnd() % (parseInt(kind.slice(1)) + 1);
    } else if (kind.startsWith('r:')) {       // r:lo:hi uniform
      const [, lo, hi] = kind.split(':').map(Number);
      v = (lo + rnd() % (hi - lo + 1)) >>> 0;
    } else if (kind.startsWith('ptr:') || kind.startsWith('str:') || kind.startsWith('sorted:') || kind.startsWith('small:')) {
      const [k, nStr] = kind.split(':');
      const n = parseInt(nStr);
      const buf = new Uint8Array(k === 'str' ? n + 1 : n);
      if (k === 'ptr') for (let j = 0; j < n; j++) buf[j] = rnd() & 0xff;
      else if (k === 'small') {               // i32 array of small values
        const dv = new DataView(buf.buffer);
        for (let j = 0; j + 4 <= n; j += 4) dv.setInt32(j, (rnd() % 201) - 100, true);
      } else if (k === 'str') {
        const len = rnd() % (n + 1);
        for (let j = 0; j < len; j++) buf[j] = 32 + (rnd() % 95);
        lastLen = len;
      } else {                                // sorted i32 array
        const dv = new DataView(buf.buffer);
        let cur = (rnd() % 50) - 25;
        for (let j = 0; j + 4 <= n; j += 4) { dv.setInt32(j, cur, true); cur += rnd() % 7; }
      }
      writes.push([cursor, buf]);
      v = cursor;
      cursor += (buf.length + 15) & ~15;
    } else {
      throw new Error('unknown kind ' + kind);
    }
    if (ty === 'i64') v = BigInt.asUintN(64, BigInt(v)); else v = v >>> 0;
    args.push([ty, v]);
  }
  return { args, writes };
}

function fmtVal(ty, v) {
  if (ty === 'i32') return 'i32:' + (v >>> 0);
  if (ty === 'i64') return 'i64:' + BigInt.asUintN(64, v).toString();
  throw new Error('result type ' + ty);
}

const vecLines = [];
const expLines = [];
for (const exp of plan.exports) {
  const rnd = mulberry32(plan.seed ^ fnv32(Buffer.from(exp.name)));
  for (let t = 0; t < plan.n; t++) {
    const { args, writes } = genVector(exp, rnd);
    vecLines.push(exp.name + '|' + args.map(([ty, v]) => ty + ':' + v.toString()).join(' ') + '|' +
      writes.map(([a, b]) => a + ':' + hex(b)).join(' '));
    const inst = instantiate();
    const mem = memOf(inst);
    let line;
    try {
      if (mem) { const u8 = new Uint8Array(mem.buffer); for (const [a, b] of writes) u8.set(b, a); }
      const jsArgs = args.map(([ty, v]) => ty === 'i64' ? BigInt.asIntN(64, v) : (v | 0));
      let r = inst.exports[exp.name](...jsArgs);
      if (exp.results.length === 0) r = [];
      else if (exp.results.length === 1) r = [r];
      const vals = exp.results.map((ty, i) => fmtVal(ty, r[i])).join(' ');
      const u8 = mem ? new Uint8Array(mem.buffer) : new Uint8Array(0);
      line = 'ok ' + vals + '|' + fnv32(u8) + ':' + u8.length;
    } catch (e) {
      if (e instanceof WebAssembly.RuntimeError || e instanceof RangeError) line = 'trap';
      else line = 'jserror ' + String(e).replace(/\n/g, ' ');
    }
    expLines.push(line);
  }
}
fs.writeFileSync(vecPath, vecLines.join('\n') + '\n');
fs.writeFileSync(expPath, expLines.join('\n') + '\n');
