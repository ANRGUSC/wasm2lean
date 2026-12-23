#!/usr/bin/env python3
"""Every vector instruction, one at a time, against V8 and wasmtime.

  python3 bench/simd_ops.py [-n VECTORS] [--seed S] [--name NAME]

The official suite checks each instruction on a fixed list of values and leaves gaps: a
wrong rounding constant in `i16x8.q15mulr_sat_s` passes it.  Here every instruction of
fixed-width SIMD is wrapped in an export that takes its operands as `i64` halves and
returns the result as `i64` halves, and is run on random lanes, on lanes from a list of
edge values, and (for the instructions that round or saturate) on lanes solved for the
boundary.  Where an engine returns a NaN lane the model must return an arithmetic NaN; every other bit
has to agree with both engines.

Writes bench/results/<NAME>/simd_ops.json; exit status 1 on any disagreement.
"""
import argparse, json, os, random, struct, subprocess, sys, time
ROOT = os.path.dirname(os.path.abspath(__file__))
TOP = os.path.dirname(ROOT)
RUNNER = os.path.join(TOP, 'lean', '.lake', 'build', 'bin', 'w2lrun')
WASM_TOOLS = os.environ.get('WASM_TOOLS', os.path.join(TOP, 'tools', 'wasm-tools', 'wasm-tools'))
sys.path.insert(0, os.environ.get('WASMTIME_PY', os.path.join(TOP, 'tools', 'wasmtime-py')))

I = {'i8x16': 8, 'i16x8': 16, 'i32x4': 32, 'i64x2': 64}
F = {'f32x4': 32, 'f64x2': 64}
M64 = (1 << 64) - 1


def ops():
    """(name, instruction text, operands, result, input lane width, float result lanes)
    operands: string of v (vector), i (i32), l (i64), f (f32), d (f64); result: v i l f d"""
    out = []

    def add(ins, args, res='v', w=8, fl=None, imm=''):
        out.append((ins.replace('.', '_') + (('_' + imm.replace(' ', '_')) if imm else ''), ins + (' ' + imm if imm else ''), args, res, w, fl))
    for o in ('and', 'andnot', 'or', 'xor'):
        add('v128.' + o, 'vv', w=32)
    add('v128.not', 'v', w=32); add('v128.bitselect', 'vvv', w=32); add('v128.any_true', 'v', 'i', 1)
    for s, w in I.items():
        for o in ('abs', 'neg'): add('%s.%s' % (s, o), 'v', w=w)
        for o in ('all_true', 'bitmask'): add('%s.%s' % (s, o), 'v', 'i', w)
        for o in ('shl', 'shr_s', 'shr_u'): add('%s.%s' % (s, o), 'vi', w=w)
        for o in ('add', 'sub', 'eq', 'ne', 'lt_s', 'gt_s', 'le_s', 'ge_s'): add('%s.%s' % (s, o), 'vv', w=w)
        if s != 'i64x2':
            for o in ('lt_u', 'gt_u', 'le_u', 'ge_u', 'min_s', 'min_u', 'max_s', 'max_u'): add('%s.%s' % (s, o), 'vv', w=w)
        if s != 'i8x16': add(s + '.mul', 'vv', w=w)
        if w <= 16:
            for o in ('add_sat_s', 'add_sat_u', 'sub_sat_s', 'sub_sat_u', 'avgr_u'): add('%s.%s' % (s, o), 'vv', w=w)
    add('i8x16.popcnt', 'v'); add('i8x16.swizzle', 'vv', w=4)
    add('i16x8.q15mulr_sat_s', 'vv', w=15); add('i32x4.dot_i16x8_s', 'vv', w=16)
    for d, s, w in (('i16x8', 'i8x16', 8), ('i32x4', 'i16x8', 16), ('i64x2', 'i32x4', 32)):
        for sg in 'su':
            if d != 'i64x2': add('%s.extadd_pairwise_%s_%s' % (d, s, sg), 'v', w=w)
            for h in ('low', 'high'):
                add('%s.extend_%s_%s_%s' % (d, h, s, sg), 'v', w=w)
                add('%s.extmul_%s_%s_%s' % (d, h, s, sg), 'vv', w=w)
    for sg in 'su':
        add('i8x16.narrow_i16x8_' + sg, 'vv', w=16); add('i16x8.narrow_i32x4_' + sg, 'vv', w=32)
        add('i32x4.trunc_sat_f32x4_' + sg, 'v', w='f32x4'); add('i32x4.trunc_sat_f64x2_%s_zero' % sg, 'v', w='f64x2')
        add('f32x4.convert_i32x4_' + sg, 'v', w=32); add('f64x2.convert_low_i32x4_' + sg, 'v', w=32)
    for s in F:
        for o in ('abs', 'neg', 'sqrt', 'ceil', 'floor', 'trunc', 'nearest'):
            add('%s.%s' % (s, o), 'v', w=s, fl=None if o in ('abs', 'neg') else s)
        for o in ('add', 'sub', 'mul', 'div', 'min', 'max'): add('%s.%s' % (s, o), 'vv', w=s, fl=s)
        for o in ('pmin', 'pmax', 'eq', 'ne', 'lt', 'gt', 'le', 'ge'): add('%s.%s' % (s, o), 'vv', w=s)
    add('f32x4.demote_f64x2_zero', 'v', w='f64x2', fl='f32x4'); add('f64x2.promote_low_f32x4', 'v', w='f32x4', fl='f64x2')
    for s, t, w in (('i8x16', 'i', 8), ('i16x8', 'i', 16), ('i32x4', 'i', 32), ('i64x2', 'l', 64), ('f32x4', 'f', 32), ('f64x2', 'd', 64)):
        add(s + '.splat', t, w=w)
        for i in range(128 // w):
            for suf in (('_s', '_u') if w <= 16 else ('',)): add('%s.extract_lane%s' % (s, suf), 'v', t, w, imm=str(i))
            add(s + '.replace_lane', 'v' + t, w=w, imm=str(i))
    r = random.Random(7)
    for _ in range(4): add('i8x16.shuffle', 'vv', imm=' '.join(str(r.randrange(32)) for _ in range(16)))
    # memory: the vector operand is written first / read afterwards at an unaligned address
    for o, n in (('load', 16), ('load8x8_s', 8), ('load8x8_u', 8), ('load16x4_s', 8), ('load16x4_u', 8), ('load32x2_s', 8),
                 ('load32x2_u', 8), ('load8_splat', 1), ('load16_splat', 2), ('load32_splat', 4), ('load64_splat', 8),
                 ('load32_zero', 4), ('load64_zero', 8), ('store', 16)):
        out.append(('v128_' + o, o, 'mem', 'v', 8, None))
    for o, k in (('8', 16), ('16', 8), ('32', 4), ('64', 2)):
        for i in range(k):
            out.append(('v128_load%s_lane_%d' % (o, i), 'load%s_lane %d' % (o, i), 'mem', 'v', 8, None))
            out.append(('v128_store%s_lane_%d' % (o, i), 'store%s_lane %d' % (o, i), 'mem', 'v', 8, None))
    return out


VEC = '(i64x2.replace_lane 1 (i64x2.splat (local.get %d)) (local.get %d))'


def func(op):
    name, ins, args, res, _, _ = op
    if args == 'mem':
        # params: x (vector), y (vector), address; memory holds y at 32..48 of a zero block
        s = '(func (export "%s") (param i64 i64 i64 i64 i32) (result i64 i64) (local v128)\n' % name
        s += '  (v128.store (i32.const 1024) %s) (v128.store (i32.const 1040) %s)\n' % (VEC % (0, 1), VEC % (2, 3))
        mn = ins.split(' ')[0]; lane = ins[len(mn):]
        if mn.startswith('store'):
            s += '  (v128.%s offset=1024%s (local.get 4) %s)\n  (local.set 5 (i8x16.add (v128.load offset=1016 (local.get 4)) (v128.load offset=1024 (local.get 4))))\n' % (mn, lane, VEC % (2, 1))
        elif 'lane' in mn:
            s += '  (local.set 5 (v128.%s offset=1024%s (local.get 4) %s))\n' % (mn, lane, VEC % (2, 1))
        else:
            s += '  (local.set 5 (v128.%s offset=1024 (local.get 4)))\n' % mn
        return s + '  (i64x2.extract_lane 0 (local.get 5)) (i64x2.extract_lane 1 (local.get 5)))'
    ps, ex, n = [], [], 0
    for a in args:
        if a == 'v': ps += ['i64', 'i64']; ex.append(VEC % (n, n + 1)); n += 2
        elif a == 'i': ps.append('i32'); ex.append('(local.get %d)' % n); n += 1
        elif a == 'l': ps.append('i64'); ex.append('(local.get %d)' % n); n += 1
        elif a == 'f': ps.append('i32'); ex.append('(f32.reinterpret_i32 (local.get %d))' % n); n += 1
        else: ps.append('i64'); ex.append('(f64.reinterpret_i64 (local.get %d))' % n); n += 1
    body = '(%s %s)' % (ins, ' '.join(ex))
    if res == 'v':
        return ('(func (export "%s") (param %s) (result i64 i64) (local v128) (local.set %d %s)\n'
                '  (i64x2.extract_lane 0 (local.get %d)) (i64x2.extract_lane 1 (local.get %d)))' % (name, ' '.join(ps), n, body, n, n))
    if res == 'f': body = '(i32.reinterpret_f32 %s)' % body
    if res == 'd': body = '(i64.reinterpret_f64 %s)' % body
    return '(func (export "%s") (param %s) (result %s) %s)' % (name, ' '.join(ps), 'i64' if res in 'ld' else 'i32', body)


def fedge(w):
    p = (lambda x: struct.unpack('<I', struct.pack('<f', x))[0]) if w == 32 else (lambda x: struct.unpack('<Q', struct.pack('<d', x))[0])
    e, m = (8, 23) if w == 32 else (11, 52)
    inf = ((1 << e) - 1) << m
    pos = [0, 1, (1 << m) - 1, 1 << m, inf, inf - 1, inf | 1 << (m - 1), inf | 1, inf | (1 << m) - 1] + [p(x) for x in (
        0.5, 1.0, 1.5, 2.5, 0.49999997, 3.0, 255.0, 65535.5, 8388607.5, 8388609.0, 2147483647.0, 2147483648.0, 4294967295.0, 4294967296.0, 1e10, 1e-10)]
    if w == 64: pos += [p(x) for x in (3.4028234663852886e38, 3.4028235677973366e38, 1.401298464324817e-45, 7.006492321624085e-46, 2147483647.5, 4294967295.5, 1.0000000596046448)]
    return pos + [x | 1 << (w - 1) for x in pos]


def vec(r, w, mode):
    """128 bits; mode 0 random, 1 edges, 2 mixed"""
    if isinstance(w, str):
        w, ed = F[w], fedge(F[w])
    else:
        w = {1: 64, 4: 8, 15: 16}.get(w, w) if w != 4 or mode == 0 else 4
        if w == 4: return sum(r.choice((r.randrange(18), r.randrange(256))) << (8 * i) for i in range(16))
        ed = [0, 1, 2, (1 << w) - 1, (1 << w) - 2, 1 << (w - 1), (1 << (w - 1)) - 1, (1 << (w - 1)) + 1,
              (1 << (w // 2)) - 1, 1 << (w // 2), 1 << (w // 2 - 1), (1 << (w // 2 - 1)) - 1,
              (1 << w) - (1 << (w // 2 - 1)), (1 << w) - (1 << (w // 2 - 1)) - 1]
    x = 0
    for i in range(128 // w):
        m = mode if mode < 2 else r.randrange(2)
        x |= (r.getrandbits(w) if m == 0 else r.choice(ed)) << (i * w)
    return x


def q15pair(r):
    """lanes whose product is next to a rounding boundary: a·b ≡ 0x3FFF, 0x4000 (mod 2^15)"""
    a = b = 0
    for i in range(8):
        p = r.getrandbits(15) * 2 + 1
        q = pow(p, -1, 1 << 15) * r.choice((0x3FFF, 0x4000, 0x3FFE)) % (1 << 15)
        a |= (p & 0xFFFF) << (16 * i); b |= (q | r.getrandbits(1) << 15) << (16 * i)
    return a, b


def vectors(op, n, r):
    name, ins, args, res, w, fl = op
    for k in range(n):
        mode = k % 3
        if args == 'mem':
            x, y = vec(r, 8, 0), vec(r, 8, 0)
            yield [x & M64, x >> 64, y & M64, y >> 64, r.randrange(17)]
            continue
        vs = q15pair(r) if w == 15 and mode == 1 else None
        same = vec(r, w, mode)
        out = []
        for j, a in enumerate(args):
            if a == 'v':
                x = vs[j] if vs else (same if r.randrange(6) == 0 else vec(r, w, mode))
                if ins == 'v128.any_true' and k % 2: x = 1 << r.randrange(128) if k % 4 == 1 else 0
                if ins.endswith('all_true') and k % 2:
                    x = vec(r, w, 0) | sum(1 << (i * w) for i in range(128 // w))
                    if k % 4 == 1: x &= ~(((1 << w) - 1) << (w * r.randrange(128 // w)))
                out += [x & M64, x >> 64]
            elif a == 'i': out.append(r.choice((r.randrange(70), r.getrandbits(32))))
            elif a == 'f': out.append(r.choice(fedge(32)) if mode else r.getrandbits(32))
            elif a == 'd': out.append(r.choice(fedge(64)) if mode else r.getrandbits(64))
            else: out.append(r.getrandbits(64))
        yield out


NODE = r'''
const fs = require('fs');
const [, , wasm, vec, out] = process.argv;
const e = new WebAssembly.Instance(new WebAssembly.Module(fs.readFileSync(wasm))).exports;
const res = [];
for (const l of fs.readFileSync(vec, 'utf8').split('\n')) {
  if (!l) continue;
  const [name, args] = l.split('|');
  const a = args.split(' ').map(x => x.startsWith('i64') ? BigInt.asIntN(64, BigInt(x.slice(4))) : Number(x.slice(4)) | 0);
  let r; try { r = e[name](...a); } catch (x) { res.push('trap'); continue; }
  if (!Array.isArray(r)) r = [r];
  res.push(r.map(v => typeof v === 'bigint' ? BigInt.asUintN(64, v).toString() : String(v >>> 0)).join(' '));
}
fs.writeFileSync(out, res.join('\n') + '\n');
'''


def nan_ok(op, args, got, ref):
    """lane by lane: equal, or both NaN where the instruction may choose (canonical if every NaN operand is)"""
    fl = op[5]
    if fl is None or got == ref: return got == ref
    w = F[fl]; m = 23 if w == 32 else 52
    g, r = got[0] | got[1] << 64, ref[0] | ref[1] << 64
    for i in range(128 // w):
        a, b = g >> (i * w) & ((1 << w) - 1), r >> (i * w) & ((1 << w) - 1)
        if a == b: continue
        ex = ((1 << (w - 1 - m)) - 1) << m
        isn = lambda x: x & ex == ex and x & ((1 << m) - 1) != 0
        if not (isn(a) and isn(b)) or not (a >> (m - 1)) & 1: return False
    return True


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('-n', type=int, default=600)
    ap.add_argument('--seed', type=int, default=1)
    ap.add_argument('--name', default='simd-ops')
    a = ap.parse_args()
    work = os.path.join(ROOT, 'results', a.name, 'work')
    os.makedirs(work, exist_ok=True)
    allops = ops()
    P = lambda f: os.path.join(work, f)
    # the vector file of the Lean runner hashes the memory after each call: the operations
    # without memory go to a module that has none
    rep, bad, t0 = {}, 0, time.time()
    import wasmtime
    for part, sel, n in (('pure', [o for o in allops if o[2] != 'mem'], a.n), ('mem', [o for o in allops if o[2] == 'mem'], max(a.n // 10, 20))):
        wat = '(module %s\n%s)\n' % ('(memory 1)' if part == 'mem' else '', '\n'.join(func(o) for o in sel))
        open(P(part + '.wat'), 'w').write(wat)
        subprocess.run([WASM_TOOLS, 'parse', P(part + '.wat'), '-o', P(part + '.wasm')], check=True)
        r = random.Random(a.seed)
        cases = []
        with open(P(part + '.vec'), 'w') as f:
            for o in sel:
                tys = ['i64'] * 4 + ['i32'] if o[2] == 'mem' else [t for c in o[2] for t in (['i64', 'i64'] if c == 'v' else ['i32'] if c in 'if' else ['i64'])]
                for v in vectors(o, n, r):
                    cases.append((o, v))
                    f.write('%s|%s|\n' % (o[0], ' '.join('%s:%d' % z for z in zip(tys, v))))
        open(P('v8.js'), 'w').write(NODE)
        subprocess.run(['node', P('v8.js'), P(part + '.wasm'), P(part + '.vec'), P(part + '.v8')], check=True)
        lean = subprocess.run([RUNNER, P(part + '.wasm'), P(part + '.vec')], capture_output=True, text=True, check=True).stdout.split('\n')
        v8 = open(P(part + '.v8')).read().split('\n')
        eng = wasmtime.Engine(); st = wasmtime.Store(eng)
        inst = wasmtime.Instance(st, wasmtime.Module.from_file(eng, P(part + '.wasm')), [])
        ex = {o[0]: inst.exports(st)[o[0]] for o in sel}
        sgn = lambda x, b: x - (1 << b) if x >> (b - 1) else x
        for k, (o, v) in enumerate(cases):
            got = [int(t.split(':')[1]) for t in lean[k].split('|')[0].split(' ')[1:]] if lean[k].startswith('ok') else lean[k]
            r8 = [int(x) for x in v8[k].split(' ')]
            fty = ex[o[0]].type(st).params
            rw = ex[o[0]](st, *[sgn(x, 64 if str(t) == 'i64' else 32) for x, t in zip(v, fty)])
            rw = rw if isinstance(rw, (list, tuple)) else [rw]
            rw = [x & (M64 if o[3] in 'vld' else 0xFFFFFFFF) for x in rw]
            d = rep.setdefault(o[0], {'vectors': 0, 'bad': 0})
            d['vectors'] += 1
            if isinstance(got, str) or not nan_ok(o, v, got, r8) or not nan_ok(o, v, got, rw):
                bad += 1; d['bad'] += 1
                d.setdefault('first', {'args': v, 'lean': got, 'v8': r8, 'wasmtime': rw})
    tot = sum(d['vectors'] for d in rep.values())
    fails = {k: d for k, d in rep.items() if d['bad']}
    json.dump({'name': a.name, 'seed': a.seed, 'exports': len(rep), 'instructions': len({o[1].split(' ')[0] for o in allops}), 'vectors': tot, 'disagreements': bad, 'per_export': rep},
              open(os.path.join(ROOT, 'results', a.name, 'simd_ops.json'), 'w'), indent=1)
    print('instructions %d  exports %d  vectors %d  disagreements %d  (%.0fs)' % (
        len({o[1].split(' ')[0] for o in allops}), len(rep), tot, bad, time.time() - t0))
    for k, d in list(fails.items())[:12]: print('  ', k, d['bad'], json.dumps(d['first']))
    sys.exit(1 if bad else 0)


if __name__ == '__main__':
    main()
