#!/usr/bin/env python3
"""Benchmark driver.

  python3 bench/run.py eval --split dev        [--filter RE] [--name NAME] [-j 2]
  python3 bench/run.py eval --split heldout     (first touch is recorded)

For every module (program x toolchain configuration):
  1. lift          wasm2lean -> lean/Generated/<Ns>.lean
  2. certify       Lean checks the file; every equation is closed by kernel_rfl
  3. audit         axioms used by all theorems stay within Lean's standard three
  4. differential  the reference semantics vs V8 on generated vectors

An *item* is one exported function with a test spec.  An item passes when
  * its function and everything it can call were lifted completely
    (no instruction without semantics on any path),
  * the decode certificate and all equations of those functions were accepted,
  * the audit is clean, and
  * all its test vectors agree with V8 (results, traps, final memory hash).
"""
import argparse, json, os, re, subprocess, sys, time, hashlib, resource
from concurrent.futures import ThreadPoolExecutor

ROOT = os.path.dirname(os.path.abspath(__file__))
TOP = os.path.dirname(ROOT)
sys.path.insert(0, TOP)
from wasm2lean.lift import ModuleLifter, Unsupported   # noqa: E402
from wasm2lean import wasmparse, check                 # noqa: E402

LEAN_DIR = os.path.join(TOP, 'lean')
LEAN_BIN = os.environ.get('LEAN_BIN', '/opt/lean/lean-4.37.1-linux/bin')
GEN = os.path.join(LEAN_DIR, 'Generated')
RUNNER = os.path.join(LEAN_DIR, '.lake', 'build', 'bin', 'w2lrun')
STD_AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}
NVEC = 16


def ns_of(mid):
    s = re.sub(r'[^A-Za-z0-9]', '_', mid)
    return 'B_' + s


def reachable(m, f):
    """functions reachable from f through direct calls; call_indirect reaches every table entry"""
    nimp = m.n_imported_funcs
    table = set()
    for mode, fs in m.elems:
        table |= set(x for x in fs if x is not None)
    seen = set()
    todo = [f]
    while todo:
        g = todo.pop()
        if g in seen or g < nimp:
            continue
        seen.add(g)

        def walk(instrs):
            for ins in instrs:
                if ins[0] in ('block', 'loop'):
                    walk(ins[2])
                elif ins[0] == 'if':
                    walk(ins[2]); walk(ins[3])
                elif ins[0] == 'call':
                    todo.append(ins[1])
                elif ins[0] == 'call_indirect':
                    todo.extend(table)
        walk(m.funcs[g - nimp][2])
    return seen


def unlimited_stack():
    try:
        resource.setrlimit(resource.RLIMIT_STACK, (resource.RLIM_INFINITY, resource.RLIM_INFINITY))
    except Exception:
        pass


def eval_module(mod, outdir, timeout, lean_jobs=1):
    mid = mod['id']
    ns = ns_of(mid)
    wasm = os.path.join(ROOT, mod['wasm'])
    data = open(wasm, 'rb').read()
    res = {'id': mid, 'split': mod['split'], 'family': mod['family'], 'cfg': mod['cfg'], 'prog': mod['prog'],
           'bytes': len(data), 'items': {}, 'errors': []}
    work = os.path.join(outdir, 'work', ns)
    os.makedirs(work, exist_ok=True)
    # ---- 1. lift, 2. certify, 3. audit
    try:
        ml = ModuleLifter(data, ns)
        m = ml.m
        ck = check.check(ml, GEN, jobs=lean_jobs, timeout=timeout)
        rep = ml.report
    except Exception as e:      # noqa
        res['errors'].append('lift: %s: %s' % (type(e).__name__, e))
        for ex in mod['exports']:
            res['items'][ex['name']] = {'lift': False, 'cert': False, 'diff': False, 'why': 'lifter crashed'}
        return res
    res['t_lift'] = ck['t_lift']
    res['lean_bytes'] = ck['lean_bytes']
    res['equations'] = rep['equations']
    res['stripped_custom'] = rep['stripped_custom']
    res['functions'] = len(rep['functions'])
    res['instrs'] = sum(f['instrs'] for f in rep['functions'].values())
    res['t_lean'] = ck['wall']
    res['cpu_lean'] = ck['cpu']
    res['rss_mb'] = ck['rss_mb']
    res['files'] = len(ck['files'])
    out = ck['out']
    timed_out = ck['timed_out']
    open(os.path.join(work, 'lean.log'), 'w').write(out)
    bad_funcs, decode_ok, other_err = check.classify(ck['bad'])
    decode_ok = decode_ok and not timed_out
    other_err = other_err or timed_out
    am = ck['audit']
    audit_ok = check.audit_clean(am)
    if am:
        res['theorems'] = am['theorems']
        res['axioms'] = am['axioms']
        res['decode_axioms'] = am['decode_axioms']
        res['decode_cert'] = rep.get('decode_cert')
    # frame contracts: counted only when the whole module was accepted (the count itself is a
    # kernel-checked theorem, `frame.count`)
    fr = rep.get('frame') or {}
    whole = not (timed_out or bad_funcs or other_err) and decode_ok and audit_ok
    res['frame_functions'] = fr.get('functions', 0)
    res['frame_framed'] = fr.get('framed', 0) if whole else 0
    res['frame_kinds'] = fr.get('kinds', {}) if whole else {}
    if timed_out:
        res['errors'].append('lean: timeout')
    elif bad_funcs or not decode_ok or other_err:
        first = re.search(r'^.*error.*$', out, re.M)
        res['errors'].append('lean: %s' % (first.group(0)[:300] if first else 'error'))
    if not am and not timed_out:
        res['errors'].append('audit line missing')
    # ---- 4. differential test
    exps = []
    for ex in mod['exports']:
        idx = rep['exports'].get(ex['name'])
        if idx is None:
            res['items'][ex['name']] = {'lift': False, 'cert': False, 'diff': False, 'why': 'export not found'}
            continue
        ps, rs = m.func_type(idx)
        exps.append({'name': ex['name'], 'params': list(ps), 'results': list(rs), 'kinds': ex['kinds'], 'idx': idx})
    fuzz = mod.get('mode') == 'fuzz'
    if fuzz:
        exps = [e for e in exps if all(t in ('i32', 'i64', 'f32', 'f64') for t in e['params'] + e['results'])]
    plan = {'seed': int(hashlib.sha256(mid.encode()).hexdigest()[:8], 16), 'n': 6 if fuzz else NVEC, 'exports': exps}
    if fuzz:
        plan['host'] = 'zero'
        plan['imports'] = [{'module': a.decode('utf8', 'replace'), 'name': b.decode('utf8', 'replace'),
                            'results': list(m.types[d[1]][1])} for a, b, d in m.imports if d[0] == 'func']
        plan['import_globals'] = [{'module': a.decode('utf8', 'replace'), 'name': b.decode('utf8', 'replace'),
                                   'type': d[1], 'mutable': d[2]} for a, b, d in m.imports if d[0] == 'global']
    json.dump(plan, open(os.path.join(work, 'plan.json'), 'w'))
    vec, expf, actf = (os.path.join(work, x) for x in ('vectors.txt', 'expected.txt', 'actual.txt'))
    t0 = time.time()
    diff = {}
    try:
        p = subprocess.run(['node', os.path.join(ROOT, 'harness.mjs'), wasm, os.path.join(work, 'plan.json'), vec, expf],
                           capture_output=True, text=True, timeout=120 + len(exps))
        if p.returncode != 0:
            raise RuntimeError('harness: ' + (p.stderr or p.stdout)[:300])
        p = subprocess.run([RUNNER] + (['--zero-host'] if fuzz else []) + [wasm, vec], capture_output=True, text=True,
                           timeout=300 + 2 * len(exps), preexec_fn=unlimited_stack)
        open(actf, 'w').write(p.stdout)
        if open(expf).read().startswith('!start trap'):
            # V8 traps while instantiating: the semantics has to trap in the start function too
            if p.returncode != 3:
                raise RuntimeError('V8 traps at instantiation, the semantics does not (runner rc=%d %s)' % (
                    p.returncode, p.stderr[:120]))
            res['start_trap'] = True
        elif p.returncode != 0:
            raise RuntimeError('runner rc=%d %s' % (p.returncode, p.stderr[:200]))
        vl = open(vec).read().split('\n')
        el = open(expf).read().split('\n')
        al = p.stdout.split('\n')
        mem_exported = any(k == 2 for _, k, _ in m.exports)
        for v, e, a in zip(vl, el, al):
            if not v:
                continue
            if not mem_exported:          # the oracle cannot see an unexported memory
                e = e.split('|')[0]
                a = a.split('|')[0]
            nm = v.split('|')[0]
            d = diff.setdefault(nm, {'n': 0, 'bad': 0, 'traps': 0, 'first': None})
            d['n'] += 1
            if e == 'trap':
                d['traps'] += 1
            if fuzz and a == 'unsupported':
                d['skipped'] = d.get('skipped', 0) + 1     # float instruction executed: outside the semantics
                continue
            if e != a or e.startswith('jserror'):
                d['bad'] += 1
                if d['first'] is None:
                    d['first'] = {'vector': v[:200], 'expected': e, 'actual': a}
    except Exception as e:      # noqa
        res['errors'].append('difftest: %s' % e)
    res['t_diff'] = time.time() - t0
    # ---- items
    for ex in exps:
        fs = reachable(m, ex['idx'])
        skipped = [f for f in fs if str(f) in rep['skipped']]
        partial = [f for f in fs if rep['functions'].get(str(f), {}).get('partial')]
        lift_ok = not skipped and not partial
        cert_ok = lift_ok and decode_ok and not other_err and audit_ok and not (fs & bad_funcs)
        d = diff.get(ex['name'])
        diff_ok = (bool(d) and d['bad'] == 0 and d['n'] > 0) or bool(res.get('start_trap'))
        if fuzz:
            # fuzz modules use floats freely: require that every equation of every reachable
            # function is accepted (partial summaries included) and that no vector disagrees
            lift_ok = not skipped
            cert_ok = lift_ok and decode_ok and not other_err and audit_ok and not (fs & bad_funcs)
            diff_ok = (d is None) or d['bad'] == 0
        it = {'lift': lift_ok, 'cert': cert_ok, 'diff': diff_ok, 'funcs': len(fs),
              'vectors': d['n'] if d else 0, 'traps': d['traps'] if d else 0}
        if not lift_ok:
            it['why'] = 'skipped %s partial %s' % (skipped, partial)
        elif not cert_ok:
            it['why'] = 'certificate rejected'
        elif not diff_ok:
            it['why'] = 'differential mismatch: %s' % (json.dumps(d['first']) if d else 'no vectors')
        res['items'][ex['name']] = it
    return res


def summarize(results, label):
    items = [(r, n, it) for r in results for n, it in r['items'].items()]
    tot = len(items)
    ok = sum(1 for _, _, it in items if it['lift'] and it['cert'] and it['diff'])
    lift = sum(1 for _, _, it in items if it['lift'])
    cert = sum(1 for _, _, it in items if it['cert'])
    diff = sum(1 for _, _, it in items if it['diff'])
    mods_ok = sum(1 for r in results if not r['errors'] and all(it['lift'] and it['cert'] and it['diff'] for it in r['items'].values()))
    lines = []
    lines.append('== %s ==' % label)
    lines.append('modules: %d/%d clean   programs: %d' % (mods_ok, len(results), len(set((r['family'], r['prog']) for r in results))))
    pct = (lambda a: '%.2f%%' % (100.0 * a / tot) if tot else 'n/a')
    lines.append('items (exported functions): %d' % tot)
    lines.append('  lifted completely     %5d  %s' % (lift, pct(lift)))
    lines.append('  kernel-certified      %5d  %s' % (cert, pct(cert)))
    lines.append('  agree with V8         %5d  %s' % (diff, pct(diff)))
    lines.append('  ALL THREE             %5d  %s' % (ok, pct(ok)))
    fams = {}
    for r, n, it in items:
        k = (r['family'], r['cfg'])
        a = fams.setdefault(k, [0, 0])
        a[1] += 1
        a[0] += 1 if (it['lift'] and it['cert'] and it['diff']) else 0
    for k in sorted(fams):
        lines.append('  %-4s %-18s %4d/%-4d' % (k[0], k[1], fams[k][0], fams[k][1]))
    lines.append('equations checked: %d   wasm instructions lifted: %d   vectors: %d (traps: %d)' % (
        sum(r.get('equations', 0) for r in results), sum(r.get('instrs', 0) for r in results),
        sum(it.get('vectors', 0) for _, _, it in items), sum(it.get('traps', 0) for _, _, it in items)))
    ff = sum(r.get('frame_functions', 0) for r in results)
    if ff:
        fd = sum(r.get('frame_framed', 0) for r in results)
        kinds = {}
        for r in results:
            for k, v in r.get('frame_kinds', {}).items():
                kinds[k] = kinds.get(k, 0) + v
        lines.append('frame contracts (kernel-checked effect other than "anything"): %d of %d functions  %.2f%%   [%s]' % (
            fd, ff, 100.0 * fd / ff, ', '.join('%s %d' % kv for kv in sorted(kinds.items()))))
    lines.append('time: lift %.1fs  lean %.1fs  difftest %.1fs' % (
        sum(r.get('t_lift', 0) for r in results), sum(r.get('t_lean', 0) for r in results), sum(r.get('t_diff', 0) for r in results)))
    return '\n'.join(lines), ok, tot


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('cmd', choices=['eval'])
    ap.add_argument('--split', required=True, choices=['dev', 'heldout', 'ood', 'fuzz', 'wild'])
    ap.add_argument('--track', default=None, help='a campaign-2 track: bench/tracks/<track>/manifest.json')
    ap.add_argument('--lean-jobs', type=int, default=1, help='parallel Lean processes inside one module')
    ap.add_argument('--filter', default=None)
    ap.add_argument('--name', default=None)
    ap.add_argument('-j', type=int, default=2)
    ap.add_argument('--timeout', type=int, default=900)
    ap.add_argument('--limit', type=int, default=0)
    ap.add_argument('--resume', action='store_true', help='keep the modules a stopped run of the same name finished')
    a = ap.parse_args()
    if a.track:
        man = json.load(open(os.path.join(ROOT, 'tracks', a.track, 'manifest.json')))
    else:
        man = json.load(open(os.path.join(ROOT, {'fuzz': 'fuzz_manifest.json', 'wild': 'wild_manifest.json'}.get(a.split, 'manifest.json'))))
    mods = [m for m in man['modules'] if m['split'] == a.split]
    if a.filter:
        mods = [m for m in mods if re.search(a.filter, m['id'])]
    if a.limit:
        mods = mods[:a.limit]
    name = a.name or ((a.track + '-' if a.track else '') + a.split + '-' + time.strftime('%Y%m%d-%H%M%S'))
    outdir = os.path.join(ROOT, 'results', name)
    os.makedirs(outdir, exist_ok=True)
    os.makedirs(GEN, exist_ok=True)
    if a.split == 'heldout':
        log = os.path.join(ROOT, 'results', 'HELDOUT_TOUCHES.log')
        rev = subprocess.run(['git', 'rev-parse', 'HEAD'], capture_output=True, text=True, cwd=TOP).stdout.strip()
        dirty = subprocess.run(['git', 'status', '--porcelain', 'wasm2lean', 'lean/Wasm2Lean'], capture_output=True, text=True, cwd=TOP).stdout.strip()
        with open(log, 'a') as f:
            f.write('%s run=%s commit=%s dirty=%s filter=%s modules=%d%s\n' % (
                time.strftime('%Y-%m-%d %H:%M:%S'), name, rev, 'yes' if dirty else 'no', a.filter, len(mods),
                (' track=' + a.track if a.track else '') + (' resume=yes' if a.resume else '')))
    t0 = time.time()
    results = []
    done = [0]

    def work(m):
        # every finished module is written at once, so that a stopped run can be resumed
        keep = os.path.join(outdir, 'done', ns_of(m['id']) + '.json')
        if a.resume and os.path.exists(keep):
            r = json.load(open(keep))
        else:
            r = eval_module(m, outdir, a.timeout, a.lean_jobs)
            os.makedirs(os.path.dirname(keep), exist_ok=True)
            json.dump(r, open(keep + '.tmp', 'w'))
            os.replace(keep + '.tmp', keep)
        done[0] += 1
        bad = [n for n, it in r['items'].items() if not (it['lift'] and it['cert'] and it['diff'])]
        if bad or r['errors']:
            print('[%d/%d] FAIL %s  %s  %s' % (done[0], len(mods), r['id'], bad[:4], '; '.join(r['errors'])[:240]), flush=True)
        elif done[0] % 20 == 0:
            print('[%d/%d] ... %.0fs' % (done[0], len(mods), time.time() - t0), flush=True)
        return r
    with ThreadPoolExecutor(max_workers=a.j) as ex:
        results = list(ex.map(work, mods))
    text, ok, tot = summarize(results, '%s%s split, run %s' % (a.track + ' track, ' if a.track else '', a.split, name))
    text += '\nwall time: %.0fs' % (time.time() - t0)
    print(text)
    json.dump({'run': name, 'split': a.split, 'track': a.track, 'results': results}, open(os.path.join(outdir, 'results.json'), 'w'), indent=1)
    open(os.path.join(outdir, 'summary.txt'), 'w').write(text + '\n')


if __name__ == '__main__':
    main()
