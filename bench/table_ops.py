#!/usr/bin/env python3
"""Random programs of table, segment and reference instructions, against V8 and wasmtime.

    python3 bench/table_ops.py --name NAME [--programs N] [--steps K] [--seed S]

bench/tables/a.wat owns two tables, a memory and passive segments; bench/tables/b.wat is a second
instance that imports them.  A program is a sequence of K calls of their exports on one live pair
of instances, so every call sees what the earlier ones left (grown tables, dropped segments,
entries of the other instance, the effects of calls that trapped).  Each result is compared step
by step: the linking semantics in both interpreters (direct style and CPS), V8, wasmtime.
Operands are drawn near the sizes of the tables and segments and at the ends of the 32-bit range.
"""
import argparse, collections, json, os, random, subprocess, sys, time
ROOT = os.path.dirname(os.path.abspath(__file__)); TOP = os.path.dirname(ROOT)
sys.path.insert(0, TOP); sys.path.insert(0, os.environ.get('WASMTIME_PY', os.path.join(TOP, 'tools', 'wasmtime-py')))
from wasm2lean import wasmparse
WT = os.environ.get('WASM_TOOLS', 'wasm-tools')
SPEC = os.path.join(TOP, 'lean', '.lake', 'build', 'bin', 'w2lspec')
JS = r'''
const fs=require('fs');const [a,b,prog]=process.argv.slice(2);const out=[];
for(const steps of JSON.parse(fs.readFileSync(prog,'utf8'))){
  const A=new WebAssembly.Instance(new WebAssembly.Module(fs.readFileSync(a)));
  const B=new WebAssembly.Instance(new WebAssembly.Module(fs.readFileSync(b)),{a:A.exports});
  const r=[];
  for(const [m,f,args,rt] of steps){
    try{const v=(m?B:A).exports[f](...args);
      r.push(rt===null?'':rt==='i32'?'i32:'+(v>>>0):'externref:'+(v===null?'null':'0.'+v));
    }catch(e){if(!(e instanceof WebAssembly.RuntimeError))throw e;r.push('trap');}
  }
  out.push(r);
}
console.log(JSON.stringify(out));
'''

ENDS = [2, 3, 5, 6, 7, 8, 9, 19, 20, 40, 41, 65536, 65537]        # sizes of the segments, tables and memory, and one more


def programs(rng, mods, n, k):
    exps = []
    for mi, m in enumerate(mods):
        for name, kind, idx in m.exports:
            if kind == 0:
                ps, rs = m.func_type(idx); exps.append((mi, bytes(name).decode(), ps, rs))
    out = []
    for _ in range(n):
        steps = []
        for _ in range(k):
            while True:
                mi, f, ps, rs = rng.choice(exps)
                if not f.startswith('drop') or rng.random() < .15:       # a dropped segment stays dropped
                    break
            args = []
            for p in ps:
                if p == 'i32':
                    r = rng.random()
                    args.append(rng.randrange(0, 4) if r < .5 else rng.randrange(0, 12) if r < .85 else rng.randrange(0, 45)
                                if r < .95 else rng.choice([0xFFFFFFFF, 0x80000000, 0xFFFFFFF8, 65535, 65530, 131072]))
                else:
                    args.append(None if rng.random() < .2 else rng.randrange(1, 1000))
            if len(args) == 3 and rng.random() < .15:       # an empty range at the very end, or past it
                args[ps.index('i32') if f.startswith('fill') else rng.randrange(2)] = rng.choice(ENDS)
                args[1 if f == 'fill_t' else 2] = 0
            if f.startswith('grow') and args[0] > 45:
                # beyond the index space, so growth has to fail; for anything large below that (0xFFFFFFF8
                # more entries still have an index) it depends on the memory of the machine
                args[0] = 0xFFFFFFFF
            steps.append((mi, f, args, rs[0] if rs else None))
        out.append(steps)
    return out


def lean(progs, paths, cps, tmp):
    lines, where = [], []
    for pi, steps in enumerate(progs):
        a, b = 2 * pi, 2 * pi + 1
        lines += ['module %d %s' % (a, paths[0]), 'register %s %d' % (b'a'.hex(), a), 'module %d %s' % (b, paths[1])]
        for mi, f, args, rt in steps:
            ty = ['externref:null' if x is None else None for x in args]
            enc = []
            for x, p in zip(args, SIGS[mi, f]):
                enc.append('i32:%d' % x if p == 'i32' else 'externref:null' if x is None else 'externref:0.%d' % x)
            where.append((pi, len(lines))); lines.append(('invoke %d %s %s' % ([a, b][mi], f.encode().hex(), ' '.join(enc))).rstrip())
    p = os.path.join(tmp, 'script%d.txt' % cps); open(p, 'w').write('\n'.join(lines) + '\n')
    r = subprocess.run([SPEC, '--link'] + (['--cps'] if cps else []) + [p], capture_output=True, text=True)
    ans = r.stdout.splitlines()
    if len(ans) != len(lines): raise SystemExit('runner: %d answers for %d lines %s' % (len(ans), len(lines), r.stderr[:300]))
    out = [[] for _ in progs]
    for pi, i in where: out[pi].append('trap' if ans[i] == 'trap' else ans[i][3:].strip() if ans[i].startswith('ok') else ans[i])
    return out


def wasmtime_run(progs, paths):
    import wasmtime
    eng = wasmtime.Engine(); ma, mb = (wasmtime.Module.from_file(eng, p) for p in paths); out = []
    for steps in progs:
        st = wasmtime.Store(eng); A = wasmtime.Instance(st, ma, []); ea = A.exports(st)
        B = wasmtime.Instance(st, mb, [ea[i.name] for i in mb.imports]); eb = B.exports(st); r = []
        for mi, f, args, rt in steps:
            try:
                v = (eb if mi else ea)[f](st, *[x if x is None or p != 'i32' else x - (1 << 32) if x >> 31 else x for x, p in zip(args, SIGS[mi, f])])
                r.append('' if rt is None else 'i32:%d' % (v & 0xFFFFFFFF) if rt == 'i32' else 'externref:' + ('null' if v is None else '0.%d' % v))
            except wasmtime.Trap:
                r.append('trap')
        out.append(r)
    return out


def main():
    global SIGS
    ap = argparse.ArgumentParser(); ap.add_argument('--name', required=True); ap.add_argument('--programs', type=int, default=400)
    ap.add_argument('--steps', type=int, default=80); ap.add_argument('--seed', type=int, default=1); a = ap.parse_args()
    t0 = time.time(); out = os.path.join(ROOT, 'results', a.name); work = os.path.join(out, 'work'); os.makedirs(work, exist_ok=True)
    paths = []
    for x in 'ab':
        p = os.path.join(work, x + '.wasm'); subprocess.run([WT, 'parse', os.path.join(ROOT, 'tables', x + '.wat'), '-o', p], check=True); paths.append(p)
    mods = [wasmparse.parse(open(p, 'rb').read()) for p in paths]
    SIGS = {(i, bytes(n).decode()): m.func_type(idx)[0] for i, m in enumerate(mods) for n, k, idx in m.exports if k == 0}
    progs = programs(random.Random(a.seed), mods, a.programs, a.steps)
    pj = os.path.join(work, 'progs.json'); json.dump(progs, open(pj, 'w')); js = os.path.join(work, 'run.js'); open(js, 'w').write(JS)
    r = subprocess.run(['node', js, paths[0], paths[1], pj], capture_output=True, text=True)
    if r.returncode: raise SystemExit(r.stderr[:1500])
    res = {'direct': lean(progs, paths, False, work), 'cps': lean(progs, paths, True, work), 'v8': json.loads(r.stdout), 'wasmtime': wasmtime_run(progs, paths)}
    bad, tally, per = [], collections.Counter(), collections.defaultdict(collections.Counter)
    for pi, steps in enumerate(progs):
        for si, s in enumerate(steps):
            got = {k: v[pi][si] for k, v in res.items()}
            per['ab'[s[0]] + '.' + s[1]]['trap' if got['v8'] == 'trap' else 'ok'] += 1
            tally['trap' if got['v8'] == 'trap' else 'ok'] += 1
            if len(set(got.values())) != 1:
                bad.append({'program': pi, 'step': si, 'call': s, 'got': got}); break
    json.dump({'run': a.name, 'seed': a.seed, 'programs': len(progs), 'steps': a.programs * a.steps, 'outcomes': dict(tally),
               'per_export': {k: dict(v) for k, v in sorted(per.items())}, 'disagreements': bad[:50], 'n_disagreements': len(bad)},
              open(os.path.join(out, 'table_ops.json'), 'w'), indent=1)
    print('programs %d  steps %d (%d traps)  exports %d  disagreements %d  (%.0fs)' % (len(progs), sum(tally.values()), tally['trap'], len(per), len(bad), time.time() - t0))
    for b in bad[:8]: print('  ', b)
    return 1 if bad else 0


if __name__ == '__main__':
    sys.exit(main())
