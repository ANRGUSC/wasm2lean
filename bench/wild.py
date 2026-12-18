#!/usr/bin/env python3
"""Out-of-distribution check on third-party binaries (not authored or compiled here).

  python3 bench/wild.py [--filter RE] [--name NAME] [--timeout S]

bench/wild/*.wasm are binaries shipped inside public npm packages (hash-wasm,
es-module-lexer, cjs-module-lexer, source-map, xxhash-wasm); see wild_fetch.sh.
There are no test specs for them, so the unit here is the *function*:
  lifted     no instruction without semantics on any path of the function
  certified  the decode certificate and every equation of the function accepted
             by the kernel, axioms within the standard three
"""
import argparse, collections, json, os, re, subprocess, sys, time
ROOT = os.path.dirname(os.path.abspath(__file__))
TOP = os.path.dirname(ROOT)
sys.path.insert(0, TOP)
sys.setrecursionlimit(100000)
from wasm2lean.lift import ModuleLifter      # noqa: E402
import run as R                              # noqa: E402


def unsupported_ops(m):
    c = collections.Counter()

    def walk(instrs):
        for ins in instrs:
            if ins[0] in ('block', 'loop'):
                walk(ins[2])
            elif ins[0] == 'if':
                walk(ins[2]); walk(ins[3])
            elif ins[0] == 'fnum':
                c['float op 0x%02x' % ins[1]] += 1
            elif ins[0] == 'other':
                c['op 0x%02x/%d' % (ins[1], ins[2])] += 1
    for _, _, body in m.funcs:
        walk(body)
    return c


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--filter', default=None)
    ap.add_argument('--name', default='wild-' + time.strftime('%Y%m%d-%H%M%S'))
    ap.add_argument('--timeout', type=int, default=1800)
    a = ap.parse_args()
    outdir = os.path.join(ROOT, 'results', a.name)
    os.makedirs(outdir, exist_ok=True)
    os.makedirs(R.GEN, exist_ok=True)
    files = sorted(f for f in os.listdir(os.path.join(ROOT, 'wild')) if f.endswith('.wasm'))
    if a.filter:
        files = [f for f in files if re.search(a.filter, f)]
    rows = []
    for f in files:
        ns = 'W_' + re.sub(r'[^A-Za-z0-9]', '_', f[:-5])
        data = open(os.path.join(ROOT, 'wild', f), 'rb').read()
        row = {'module': f, 'bytes': len(data)}
        t0 = time.time()
        try:
            ml = ModuleLifter(data, ns)
            src = ml.lift()
        except Exception as e:      # noqa
            row.update(error='lifter: %s: %s' % (type(e).__name__, str(e)[:200]), funcs=0, lifted=0, certified=0)
            rows.append(row)
            print('%-40s LIFTER ERROR %s' % (f, row['error']), flush=True)
            continue
        rep = ml.report
        row['t_lift'] = time.time() - t0
        lean_file = os.path.join(R.GEN, ns + '.lean')
        open(lean_file, 'w').write(src)
        nfun = len(ml.m.funcs)
        partial = [k for k, v in rep['functions'].items() if v['partial']]
        skipped = list(rep['skipped'])
        row.update(funcs=nfun, lean_bytes=len(src), equations=rep['equations'],
                   instrs=sum(v['instrs'] for v in rep['functions'].values()),
                   stripped_custom=rep['stripped_custom'], unsupported=dict(unsupported_ops(ml.m).most_common(6)))
        t0 = time.time()
        env = dict(os.environ, LEAN_PATH=os.path.join(R.LEAN_DIR, '.lake', 'build', 'lib', 'lean'))
        try:
            p = subprocess.run([os.path.join(R.LEAN_BIN, 'lean'), lean_file], capture_output=True, text=True, env=env,
                               timeout=a.timeout, cwd=R.LEAN_DIR, preexec_fn=R.unlimited_stack)
            out = p.stdout + p.stderr
            timed_out = False
        except subprocess.TimeoutExpired:
            out, timed_out = '', True
        row['t_lean'] = time.time() - t0
        open(os.path.join(outdir, ns + '.lean.log'), 'w').write(out)
        decl_at = [(i, mm.group(1)) for i, line in enumerate(src.split('\n'), 1)
                   for mm in [re.match(r'(?:theorem|def|defnode)\s+([\w.]+)', line)] if mm]
        bad, decode_ok, other = set(), not timed_out, timed_out
        for mm in re.finditer(r'^[^\n:]*:(\d+):\d+: error', out, re.M):
            ln = int(mm.group(1)); name = None
            for i, nm in decl_at:
                if i <= ln: name = nm
                else: break
            fm = re.match(r'f(\d+)(?:\.|$)', name or '')
            if name in ('decode_eq', 'bytes', 'module'): decode_ok = False
            elif fm: bad.add(fm.group(1))
            else: other = True
        am = re.search(r'w2l_audit theorems=(\d+) axioms=\[(.*?)\] decode_axioms=\[(.*?)\]', out, re.S)
        audit_ok = False
        if am:
            axs = set(x.strip() for x in am.group(2).split(',') if x.strip())
            daxs = set(x.strip() for x in am.group(3).split(',') if x.strip())
            allowed = R.STD_AXIOMS | (R.NATIVE_AXIOMS if rep.get('decode_cert') == 'native' else set())
            audit_ok = axs <= R.STD_AXIOMS and daxs <= allowed
        row['decode_cert'] = rep.get('decode_cert')
        lifted = [k for k in rep['functions'] if k not in partial]
        certified = [k for k in lifted if decode_ok and not other and audit_ok and k not in bad]
        row.update(lifted=len(lifted), certified=len(certified), partial=len(partial), skipped=len(skipped),
                   decode_ok=decode_ok, audit_ok=audit_ok, timed_out=timed_out, bad_funcs=sorted(bad)[:10])
        if not decode_ok or other or bad:
            first = re.search(r'^.*error.*$', out, re.M)
            row['lean_error'] = first.group(0)[:300] if first else ('timeout' if timed_out else 'error')
        rows.append(row)
        print('%-40s %6dB funcs=%-4d lifted=%-4d certified=%-4d eqs=%-5d lean=%.0fs %s' % (
            f, len(data), nfun, len(lifted), len(certified), rep['equations'], row['t_lean'],
            row.get('lean_error', '')[:120]), flush=True)
        json.dump(rows, open(os.path.join(outdir, 'wild.json'), 'w'), indent=1)
    F = sum(r['funcs'] for r in rows); L = sum(r['lifted'] for r in rows); C = sum(r['certified'] for r in rows)
    print('\nmodules %d   functions %d   lifted %d (%.1f%%)   certified %d (%.1f%%)' % (
        len(rows), F, L, 100.0 * L / max(F, 1), C, 100.0 * C / max(F, 1)))


if __name__ == '__main__':
    main()
