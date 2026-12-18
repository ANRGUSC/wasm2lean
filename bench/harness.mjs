// Differential-test oracle: runs a module in V8 on generated vectors.
//   node harness.mjs module.wasm plan.json vectors.txt expected.txt
// plan.json: { seed, n, exports: [{name, params:[ty], results:[ty], kinds:[kind]}] }
// Vector line (shared with the Lean runner):  name|i32:N i64:N f32:BITS f64:BITS ...|addr:hex addr:hex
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

let probe;
try {
  probe = instantiate();
} catch (e) {
  // instantiation itself traps (start function, or an active segment out of bounds): this
  // is the whole observable behaviour of the module
  if (e instanceof WebAssembly.RuntimeError) {
    fs.writeFileSync(vecPath, '');
    fs.writeFileSync(expPath, '!start trap\n');
    process.exit(0);
  }
  throw e;
}
let scratch = 32768;
if (probe.exports.__heap_base instanceof WebAssembly.Global) {
  scratch = (Number(probe.exports.__heap_base.value) + 15) & ~15;
}

const EDGE32 = [0, 1, 2, 3, 7, 31, 32, 255, 256, 0x7fff, 0x8000, 0xffff, 0x7fffffff, 0x80000000, 0xffffffff, 0xfffffffe];
const EDGE64 = [0n, 1n, 2n, 63n, 64n, 0xffffffffn, 0x100000000n, 0x7fffffffffffffffn, 0x8000000000000000n, 0xffffffffffffffffn];

function hex(u8) { return Array.from(u8, b => b.toString(16).padStart(2, '0')).join(''); }

// ---- floats --------------------------------------------------------------------------
// Float arguments and results are raw bit patterns (f32:<bits>, f64:<bits>, in decimal).
// The JS API does not preserve NaN payloads, so exports with a float in their signature
// are called through a generated wrapper module that takes and returns integers and
// reinterprets them next to the call.
const EDGEF32 = [0x00000000, 0x80000000, 0x3f800000, 0xbf800000, 0x7f800000, 0xff800000,
  0x7fc00000, 0xffc00000, 0x7fa00000, 0x7fc00001, 0xffffffff, 0x7f800001,
  0x00000001, 0x007fffff, 0x00800000, 0x7f7fffff, 0xff7fffff, 0x3f000000, 0xbf000000, 0x3fc00000,
  0x40200000, 0xc0200000, 0x4f000000, 0xcf000000, 0x4f800000, 0x5f000000, 0xdf000000, 0x5f800000,
  0x4effffff, 0xcf000001, 0x4f7fffff, 0x5effffff, 0xbf7fffff, 0x4b800000, 0x4b000000, 0x3effffff];
const EDGEF64 = [0x0000000000000000n, 0x8000000000000000n, 0x3ff0000000000000n, 0xbff0000000000000n,
  0x7ff0000000000000n, 0xfff0000000000000n, 0x7ff8000000000000n, 0xfff8000000000000n,
  0x7ff4000000000000n, 0x7ff8000000000001n, 0xffffffffffffffffn, 0x7ff0000000000001n,
  0x0000000000000001n, 0x000fffffffffffffn, 0x0010000000000000n, 0x7fefffffffffffffn, 0xffefffffffffffffn,
  0x3fe0000000000000n, 0xbfe0000000000000n, 0x3ff8000000000000n, 0x4004000000000000n, 0xc004000000000000n,
  0x41e0000000000000n, 0xc1e0000000000000n, 0x41f0000000000000n, 0x43e0000000000000n, 0xc3e0000000000000n,
  0x43f0000000000000n, 0x41dfffffffc00000n, 0xc1e0000000200000n, 0x41efffffffe00000n, 0xbfefffffffffffffn,
  0x4340000000000000n, 0x4330000000000000n, 0x3fdfffffffffffffn, 0x47efffffe0000000n, 0x36a0000000000000n];
const fbuf = new DataView(new ArrayBuffer(8));
function f32bits(x) { fbuf.setFloat32(0, x, true); return fbuf.getUint32(0, true); }
function f64bits(x) { fbuf.setFloat64(0, x, true); return fbuf.getBigUint64(0, true); }
/** a number of moderate size: the ordinary inputs of numeric code */
function moderate(rnd) {
  const k = rnd() % 6;
  if (k === 0) return (rnd() % 201) - 100;
  if (k === 1) return ((rnd() % 401) - 200) / 2;
  if (k === 2) return ((rnd() % 2000001) - 1000000) / 1000;
  if (k === 3) return (rnd() / 4294967296) * 2 - 1;
  if (k === 4) return Math.pow(2, (rnd() % 81) - 40) * ((rnd() & 1) ? 1 : -1);
  return ((rnd() | 0) + rnd() / 4294967296);
}
function genF32(rnd) {
  const k = rnd() % 4;
  if (k === 0) return EDGEF32[rnd() % EDGEF32.length];
  if (k === 1) return rnd();
  return f32bits(moderate(rnd));
}
function genF64(rnd) {
  const k = rnd() % 4;
  if (k === 0) return EDGEF64[rnd() % EDGEF64.length];
  if (k === 1) return (BigInt(rnd()) << 32n) | BigInt(rnd());
  return f64bits(moderate(rnd));
}

const isF = t => t === 'f32' || t === 'f64';
const TY = { i32: 0x7f, i64: 0x7e, f32: 0x7d, f64: 0x7c };
function uleb(n) { const o = []; do { let b = n & 0x7f; n >>>= 7; if (n) b |= 0x80; o.push(b); } while (n); return o; }
function section(id, body) { return [id, ...uleb(body.length), ...body]; }
function vec(items) { return [...uleb(items.length), ...items.flat()]; }
function nameBytes(sn) { const b = Array.from(Buffer.from(sn, 'utf8')); return [...uleb(b.length), ...b]; }
const asInt = t => (t === 'f32' ? 'i32' : t === 'f64' ? 'i64' : t);
/** wrapper module: import "m" <name>, export <name> with every float replaced by the integer
    of the same width */
function wrapperModule(exps) {
  const types = [], imports = [], funcs = [], exports_ = [], codes = [];
  exps.forEach((e, i) => {
    const ft = (ps, rs) => [0x60, ...vec(ps.map(t => [TY[t]])), ...vec(rs.map(t => [TY[t]]))];
    types.push(ft(e.params, e.results), ft(e.params.map(asInt), e.results.map(asInt)));
    imports.push([...nameBytes('m'), ...nameBytes(e.name), 0x00, ...uleb(2 * i)]);
    funcs.push(uleb(2 * i + 1));
    exports_.push([...nameBytes(e.name), 0x00, ...uleb(exps.length + i)]);
    const np = e.params.length, nr = e.results.length;
    const body = [];
    e.params.forEach((t, j) => {
      body.push(0x20, ...uleb(j));
      if (t === 'f32') body.push(0xbe); else if (t === 'f64') body.push(0xbf);
    });
    body.push(0x10, ...uleb(i));
    const cast = t => { if (t === 'f32') body.push(0xbc); else if (t === 'f64') body.push(0xbd); };
    let locals = [];
    if (nr === 1) cast(e.results[0]);
    else if (nr > 1) {
      locals = e.results.map(t => [1, TY[asInt(t)]]);
      for (let j = nr - 1; j >= 0; j--) { cast(e.results[j]); body.push(0x21, ...uleb(np + j)); }
      for (let j = 0; j < nr; j++) body.push(0x20, ...uleb(np + j));
    }
    body.push(0x0b);
    const fn = [...vec(locals), ...body];
    codes.push([...uleb(fn.length), ...fn]);
  });
  return new Uint8Array([0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00,
    ...section(1, vec(types)), ...section(2, vec(imports)), ...section(3, vec(funcs)),
    ...section(7, vec(exports_)), ...section(10, vec(codes))]);
}
const floatExps = plan.exports.filter(e => e.params.some(isF) || e.results.some(isF));
const wrapMod = floatExps.length ? new WebAssembly.Module(wrapperModule(floatExps)) : null;
const wrapped = new Set(floatExps.map(e => e.name));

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
    } else if (kind === 'f32') {
      v = genF32(rnd);
    } else if (kind === 'f64') {
      v = genF64(rnd);
    } else if (kind.startsWith('fr:')) {      // fr:lo:hi uniform real
      const [, lo, hi] = kind.split(':').map(Number);
      const x = lo + (rnd() / 4294967296) * (hi - lo);
      v = ty === 'f32' ? f32bits(x) : f64bits(x);
    } else if (kind.startsWith('f32s:') || kind.startsWith('f64s:')) {   // array of n floats
      const wide = kind.startsWith('f64s:');
      const n = parseInt(kind.split(':')[1]);
      const buf = new Uint8Array(n * (wide ? 8 : 4));
      const dv = new DataView(buf.buffer);
      for (let j = 0; j < n; j++) {
        if (wide) dv.setBigUint64(8 * j, (rnd() % 8 === 0) ? genF64(rnd) : f64bits(moderate(rnd)), true);
        else dv.setUint32(4 * j, (rnd() % 8 === 0) ? genF32(rnd) : f32bits(moderate(rnd)), true);
      }
      writes.push([cursor, buf]);
      v = cursor;
      cursor += (buf.length + 15) & ~15;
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
    if (ty === 'i64' || ty === 'f64') v = BigInt.asUintN(64, BigInt(v)); else v = v >>> 0;
    args.push([ty, v]);
  }
  return { args, writes };
}

function fmtVal(ty, v) {
  if (ty === 'i32' || ty === 'f32') return ty + ':' + (v >>> 0);
  if (ty === 'i64' || ty === 'f64') return ty + ':' + BigInt.asUintN(64, v).toString();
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
      const jsArgs = args.map(([ty, v]) => (ty === 'i64' || ty === 'f64') ? BigInt.asIntN(64, v) : (v | 0));
      const callee = wrapped.has(exp.name)
        ? new WebAssembly.Instance(wrapMod, { m: inst.exports }).exports[exp.name]
        : inst.exports[exp.name];
      let r = callee(...jsArgs);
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
