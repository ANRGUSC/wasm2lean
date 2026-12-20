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
from wasm2lean.lift import ModuleLifter, float_op      # noqa: E402
from wasm2lean import check                  # noqa: E402
import run as R                              # noqa: E402


def unsupported_ops(m):
    c = collections.Counter()

    def walk(instrs):
        for ins in instrs:
            if ins[0] in ('block', 'loop'):
                walk(ins[2])
            elif ins[0] == 'if':
                walk(ins[2]); walk(ins[3])
            elif ins[0] in ('fnum', 'other') and float_op(ins) is not None:
                pass
            elif ins[0] == 'fnum':
                c['float op 0x%02x' % ins[1]] += 1
            elif ins[0] == 'other':
                c['op 0x%02x/%d' % (ins[1], ins[2])] += 1
    for _, _, body in m.funcs:
        walk(body)
    return c


def save_rows(path, rows):
    # A crash during the next write should not lose an earlier first touch.
    with open(path + '.tmp', 'w') as f:
        json.dump(rows, f, indent=1)
        f.write('\n')
    os.replace(path + '.tmp', path)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--filter', default=None)
    ap.add_argument('--name', default='wild-' + time.strftime('%Y%m%d-%H%M%S'))
    ap.add_argument('--timeout', type=int, default=3600)
    ap.add_argument('-j', type=int, default=3, help='Lean processes in parallel (modules written as several files)')
    ap.add_argument('--dir', default=os.path.join(ROOT, 'wild'), help='directory of .wasm files (default bench/wild)')
    ap.add_argument('--prefix', default='W_', help='namespace prefix of the generated Lean')
    ap.add_argument('--resume', action='store_true', help='keep the modules already in the run\'s wild.json, do the rest')
    ap.add_argument('--by-size', action='store_true', help='smallest module first (default: by name)')
    g = ap.add_mutually_exclusive_group()
    g.add_argument('--split', dest='split', action='store_true', default=None, help='always write several files')
    g.add_argument('--single', dest='split', action='store_false', help='always write one file')
    a = ap.parse_args()
    outdir = os.path.join(ROOT, 'results', a.name)
    os.makedirs(outdir, exist_ok=True)
    os.makedirs(R.GEN, exist_ok=True)
    files = sorted(f for f in os.listdir(a.dir) if f.endswith('.wasm'))
    if a.filter:
        files = [f for f in files if re.search(a.filter, f)]
    if not files:
        ap.error('no .wasm files selected')
    if a.by_size:
        files.sort(key=lambda f: os.path.getsize(os.path.join(a.dir, f)))
    rows = []
    wj = os.path.join(outdir, 'wild.json')
    if a.resume and os.path.exists(wj):
        rows = json.load(open(wj))
    done = set(r['module'] for r in rows)
    for f in files:
        if f in done:
            print('%-40s (kept from the earlier run)' % f, flush=True)
            continue
        ns = a.prefix + re.sub(r'[^A-Za-z0-9]', '_', f[:-5])
        data = open(os.path.join(a.dir, f), 'rb').read()
        row = {'module': f, 'bytes': len(data)}
        try:
            ml = ModuleLifter(data, ns)
            ck = check.check(ml, R.GEN, jobs=a.j, timeout=a.timeout, split=a.split)
        except Exception as e:      # noqa
            row.update(error='lifter: %s: %s' % (type(e).__name__, str(e)[:200]), funcs=0, lifted=0, certified=0)
            rows.append(row)
            save_rows(wj, rows)
            print('%-40s LIFTER ERROR %s' % (f, row['error']), flush=True)
            continue
        rep = ml.report
        row['t_lift'] = ck['t_lift']
        nfun = len(ml.m.funcs)
        partial = [k for k, v in rep['functions'].items() if v['partial']]
        skipped = list(rep['skipped'])
        row.update(funcs=nfun, lean_bytes=ck['lean_bytes'], equations=rep['equations'],
                   instrs=sum(v['instrs'] for v in rep['functions'].values()),
                   stripped_custom=rep['stripped_custom'], unsupported=dict(unsupported_ops(ml.m).most_common(6)),
                   files=len(ck['files']), t_lean=ck['wall'], cpu_lean=ck['cpu'], rss_mb=ck['rss_mb'],
                   jobs=a.j, per_file=ck.get('per_file'))
        out, timed_out = ck['out'], ck['timed_out']
        open(os.path.join(outdir, ns + '.lean.log'), 'w').write(out)
        badf, decode_ok, other = check.classify(ck['bad'])
        bad = set(str(x) for x in badf)
        decode_ok = decode_ok and not timed_out
        other = other or timed_out
        audit_ok = check.audit_clean(ck['audit'])
        row['decode_cert'] = rep.get('decode_cert')
        row['theorems'] = ck['audit']['theorems'] if ck['audit'] else None
        lifted = [k for k in rep['functions'] if k not in partial]
        certified = [k for k in lifted if decode_ok and not other and audit_ok and k not in bad]
        row.update(lifted=len(lifted), certified=len(certified), partial=len(partial), skipped=len(skipped),
                   decode_ok=decode_ok, audit_ok=audit_ok, timed_out=timed_out, bad_funcs=sorted(bad)[:10])
        fr = rep.get('frame') or {}
        whole = decode_ok and not other and not bad and audit_ok
        row.update(frame_functions=fr.get('functions', 0), frame_framed=fr.get('framed', 0) if whole else 0,
                   frame_kinds=fr.get('kinds', {}) if whole else {})
        if not decode_ok or other or bad:
            first = re.search(r'^.*error.*$', out, re.M)
            row['lean_error'] = first.group(0)[:300] if first else ('timeout' if timed_out else 'error')
        rows.append(row)
        print('%-40s %6dB funcs=%-4d lifted=%-4d certified=%-4d eqs=%-5d files=%-3d lean=%.0fs cpu=%.0fs rss=%.0fMB %s' % (
            f, len(data), nfun, len(lifted), len(certified), rep['equations'], row['files'], row['t_lean'], row['cpu_lean'], row['rss_mb'],
            row.get('lean_error', '')[:120]), flush=True)
        save_rows(wj, rows)
    F = sum(r['funcs'] for r in rows); L = sum(r['lifted'] for r in rows); C = sum(r['certified'] for r in rows)
    print('\nmodules %d   functions %d   lifted %d (%.1f%%)   certified %d (%.1f%%)' % (
        len(rows), F, L, 100.0 * L / max(F, 1), C, 100.0 * C / max(F, 1)))
    ff = sum(r.get('frame_functions', 0) for r in rows); fd = sum(r.get('frame_framed', 0) for r in rows)
    if ff:
        print('frame contracts (kernel-checked effect other than "anything"): %d of %d functions  %.2f%%' % (fd, ff, 100.0 * fd / ff))
    if any(r.get('error') for r in rows):
        sys.exit(1)


if __name__ == '__main__':
    main()
