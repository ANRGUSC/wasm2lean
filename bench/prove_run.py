#!/usr/bin/env python3
"""Push-button properties over a split of the corpus (workstream E).

  python3 bench/prove_run.py --split dev [--track T] [--filter RE] [--name RUN] [-j N] [--no-pairs]

For every module: lift, certify, then ask Lean for the properties of every function
(wasm2lean/prove.py): the exact trap condition, the fuel bound, the observation.  For
every program with several builds: every pair of builds, every function both export, the
equivalence of the two (same results, trap or exit, host trace).

A property counts only if Lean added the theorem.  A theorem that needed `bv_decide` is
counted apart from the kernel-only ones, with its axioms.  Functions with loops are counted
apart from the functions without.

Writes bench/results/<run>/{results.json,summary.txt}.
"""
import argparse, json, os, pickle, re, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor

ROOT = os.path.dirname(os.path.abspath(__file__))
TOP = os.path.dirname(ROOT)
sys.path.insert(0, TOP)
from wasm2lean.lift import ModuleLifter      # noqa: E402
from wasm2lean import prove                  # noqa: E402

GEN = os.path.join(TOP, 'lean', 'Generated')
STD = prove.STD


def ns_of(mid):
    return 'E_' + re.sub(r'[^A-Za-z0-9]', '_', mid)


def slim(v):
    """a verdict without the bulk (the residual is kept short)"""
    out = {k: v[k] for k in ('status', 'kernel_only', 'derivation') if k in v}
    if 'hyps' in v:
        out['hyps'] = len(v['hyps'])
        out['named'] = v.get('named', [])
    if v.get('axioms') is not None:
        out['axioms'] = sorted(set('bv_decide (native)' if a.startswith('_native.bv_decide') else a for a in v['axioms']))
    if 'residual' in v:
        out['residual'] = v['residual'][:400]
    if 'why' in v:
        out['why'] = v['why'][:400]
    if 'theorem' in v:
        out['theorem'] = v['theorem']
    for key in ('direct', 'projection'):
        if key in v:
            out[key] = slim(v[key])
    if v.get('data'):
        out['data'] = v['data']
    for k in ('tied', 'tied_sp'):
        if v.get(k):
            out[k] = v[k]
    return out


def eval_module(mod, timeout, keep):
    data = open(os.path.join(ROOT, mod['wasm']), 'rb').read()
    out = {'id': mod['id'], 'family': mod['family'], 'cfg': mod['cfg'], 'prog': mod['prog'], 'functions': {},
           'wall': 0.0, 'error': '', 'certified': False, 'frame': None}
    try:
        ml = ModuleLifter(data, ns_of(mod['id']))
        r = prove.run_module(ml, GEN, jobs=1, timeout=timeout)
    except Exception as e:      # noqa
        out['error'] = '%s: %s' % (type(e).__name__, e)
        return out
    keep[mod['id']] = r
    out['certified'] = r['certified']
    out['wall'] = r['wall']
    out['check_wall'] = r['check']['wall']
    if not r['certified']:
        check = r['check']
        out['lift_failure'] = {
            'timed_out': check['timed_out'],
            'failed_files': check['bad'],
            'rss_mb': round(check['rss_mb'], 1),
            'last_output': check['out'][-1200:],
        }
    fr = getattr(ml, 'frame_report', None) or {}
    out['frame'] = {'functions': fr.get('functions'), 'framed': fr.get('framed') if r['certified'] else 0}
    out.update(rc=r.get('rc'), timed_out=r.get('timed_out', False))
    for f, e in r['functions'].items():
        d = {k: e[k] for k in ('name', 'kind', 'attempted', 'why', 'frame', 'fuel')}
        if e['attempted']:
            d['tree'] = e.get('tree', False)
            d['obs'] = e.get('obs', False)
            d['no_trap'] = slim(e.get('no_trap', {'status': 'failed'}))
            d['terminates'] = slim(e.get('terminates', {'status': 'failed'}))
        if 'loop' in e:
            lp = e['loop']
            d['loop'] = {'attempted': lp['attempted'], 'why': lp['why'], 'headers': lp['headers'], 'fuel': lp['fuel']}
            if lp['attempted']:
                d['loop']['no_trap'] = slim(lp.get('no_trap', {'status': 'failed'}))
        out['functions'][str(f)] = d
    errs = [ln for ln in r['out'].split('\n') if ': error' in ln]
    out['first_error'] = errs[0][:300] if errs else ''
    if 'again' in r:
        out['again'] = r['again']
    return out


def eval_pair(prog, ma, mb, keep, timeout):
    out = {'prog': prog, 'family': ma['family'], 'a': ma['id'], 'b': mb['id'], 'cfg': '%s / %s' % (ma['cfg'], mb['cfg']),
           'pairs': [], 'wall': 0.0, 'error': ''}
    ra, rb = keep.get(ma['id']), keep.get(mb['id'])
    if ra is None or rb is None:
        out['error'] = 'a module of the pair was not evaluated'
        return out
    try:
        pairs = prove.match_exports(ra['prover'].m, rb['prover'].m)
        r = prove.run_equiv(ra, rb, pairs, GEN, timeout=timeout)
    except Exception as e:      # noqa
        out['error'] = '%s: %s' % (type(e).__name__, e)
        return out
    out['wall'] = r['wall']
    out.update(rc=r.get('rc'), timed_out=r.get('timed_out', False))
    for e in r['pairs']:
        d = slim(e)
        d.update(label=e['label'], kind=e['kind'])
        if 'state' in e:
            d['state'] = slim(e['state'])
        out['pairs'].append(d)
    errs = [ln for ln in r['out'].split('\n') if ': error' in ln]
    out['first_error'] = errs[0][:300] if errs else ''
    return out


def count_verdicts(vs):
    c = {'proved': 0, 'kernel': 0, 'bv': 0, 'residual': 0, 'failed': 0}
    for v in vs:
        st = v['status']
        if st == 'proved':
            c['proved'] += 1
            c['kernel' if v.get('kernel_only') else 'bv'] += 1
        elif st == 'residual':
            c['residual'] += 1
        else:
            c['failed'] += 1
    return c


def pct(a, b):
    return '%d of %d (%.1f%%)' % (a, b, 100.0 * a / b) if b else '0 of 0'


def summarize(mods, pairs, label):
    L = ['push-button properties: ' + label, '']
    fs = [(m, f) for m in mods for f in m['functions'].values()]
    nmod = len(mods)
    cert = sum(1 for m in mods if m['certified'])
    L.append('modules: %d (%d certified)   functions: %d' % (nmod, cert, len(fs)))
    framed = sum((m['frame'] or {}).get('framed') or 0 for m in mods if m['certified'])
    ftot = sum((m['frame'] or {}).get('functions') or 0 for m in mods)
    L.append('frame contract (theorem fN.frame, checked with the module): %s' % pct(framed, ftot))
    stopped = [r for r in mods + (pairs or []) + [m['again'] for m in mods if m.get('again')]
               if r.get('timed_out') or (r.get('rc') or 0) < 0]
    if stopped:
        nt = sum(bool(r.get('timed_out')) for r in stopped)
        L.append('Lean did not finish: %d timeouts, %d other signals (including memory watchdog)' %
                 (nt, len(stopped) - nt))
    ag = [m['again'] for m in mods if m.get('again')]
    if ag:
        L.append('modules whose property file had an error, compiled again without the functions that failed and their '
                 'callers (for the comparisons of builds): %d, of which with an .olean: %d, functions left out: %d' % (
                     len(ag), sum(1 for g in ag if g['olean']), sum(len(g['left_out']) for g in ag)))
    L.append('')
    for kind in ('loop-free', 'looping'):
        ks = [f for _, f in fs if f['kind'] == kind]
        at = [f for f in ks if f['attempted']]
        L.append('%s functions: %d   attempted: %d' % (kind, len(ks), len(at)))
        why = {}
        for f in ks:
            if not f['attempted']:
                why[f['why']] = why.get(f['why'], 0) + 1
        if why:
            L.append('  not attempted: ' + ', '.join('%s %d' % kv for kv in sorted(why.items(), key=lambda kv: -kv[1])))
        if kind == 'looping':
            own = [f for f in ks if 'loop' in f]
            la = [f for f in own if f['loop']['attempted']]
            L.append('  with a loop of their own: %d   trap-freedom attempted (loops not nested, no memory access): %d'
                     % (len(own), len(la)))
            vs = [f['loop']['no_trap'] for f in la]
            c = count_verdicts(vs)
            cond = [v for v in vs if v['status'] == 'conditional']
            L.append('      proved for all inputs (fN.never_traps.holds): %s  (kernel only %d, with bv_decide %d)'
                     % (pct(c['proved'], len(la)), c['kernel'], c['bv']))
            L.append('      proved where a computed test is false (fN.loop_nt; the test is sufficient, not exact): %d  (kernel only %d)'
                     % (len(cond), sum(1 for v in cond if v.get('kernel_only'))))
            L.append('      not proved (the trap test of one iteration is not an invariant, or Lean did not finish): %d'
                     % (len(la) - c['proved'] - len(cond)))
            lw = {}
            for f in own:
                if not f['loop']['attempted']:
                    lw[f['loop']['why']] = lw.get(f['loop']['why'], 0) + 1
            if lw:
                L.append('      loops not attempted: ' + ', '.join('%s %d' % kv for kv in sorted(lw.items(), key=lambda kv: -kv[1])))
            L.append('  summary, exact trap condition, fuel bound: not attempted for a function with a loop')
        if not at:
            L.append('')
            continue
        tree = sum(1 for f in at if f.get('tree'))
        L.append('  summary derived (fN.sx): %s' % pct(tree, len(at)))
        for key, title, res in (('no_trap', 'trap condition (fN.trapsx)', 'exact condition derived (the function can trap)'),
                                ('terminates', 'fuel bound (fN.oofx)', 'exact condition derived (the bound is not enough)')):
            c = count_verdicts([f[key] for f in at])
            L.append('  %s: decided for %s' % (title, pct(c['proved'] + c['residual'], len(at))))
            L.append('      proved `false` for all inputs: %d  (kernel only %d, with bv_decide %d)' % (c['proved'], c['kernel'], c['bv']))
            L.append('      %s: %d' % (res, c['residual']))
            L.append('      Lean did not derive it: %d' % c['failed'])
        frames = sum(1 for f in at if f['frame'])
        L.append('  of the attempted, with a stack frame (hypotheses on the stack pointer): %d' % frames)
        L.append('')
    if pairs is not None:
        ps = [(p, e) for p in pairs for e in p['pairs']]
        L.append('build pairs (one function exported by two builds of one program): %d in %d pairs of modules' % (len(ps), len(pairs)))
        for kind in ('loop-free', 'looping'):
            ks = [e for _, e in ps if e['kind'] == kind]
            at = [e for e in ks if e['status'] != 'not attempted']
            c = count_verdicts(at)
            L.append('  %s in both builds: %d' % (kind, len(ks)) if kind == 'loop-free' else '  looping in a build: %d' % len(ks))
            L.append('      proved equivalent: %s  (kernel only %d, with bv_decide %d)' % (pct(c['proved'], len(ks)), c['kernel'], c['bv']))
            nd = sum(1 for e in at if e['status'] == 'proved' and any(h.startswith('hdat') for h in e.get('named', [])))
            L.append('          of these, under the hypothesis that a data segment of a build is still in the memory '
                     '(a lookup table): %d; without any such hypothesis: %s' % (nd, pct(c['proved'] - nd, len(ks))))
            nt = sum(1 for e in at if e['status'] == 'proved' and e.get('tied'))
            L.append('          of these, read a global other than the stack pointer that the statement ties to the '
                     'corresponding global of the other build (they start equal): %d' % nt)
            ns = sum(1 for e in at if e['status'] == 'proved' and e.get('tied_sp'))
            L.append('          of these, the stack pointers tied although only one build has a frame: %d' % ns)
            L.append('      attempted, not proved: %d  (a case left open %d, Lean did not finish %d)' % (
                c['residual'] + c['failed'], c['residual'], c['failed']))
            why = {}
            for e in ks:
                if e['status'] == 'not attempted':
                    w = re.sub(r'^(first|second) build: ', '', e.get('why', ''))
                    why[w] = why.get(w, 0) + 1
            L.append('      not attempted: %d%s' % (len(ks) - len(at), '  (' + ', '.join('%s %d' % kv for kv in sorted(why.items(), key=lambda kv: -kv[1])) + ')' if why else ''))
            sk = [e['state'] for e in ks if 'state' in e]
            if sk:
                sa = [v for v in sk if v['status'] != 'not attempted']
                cs = count_verdicts(sa)
                nd = sum(1 for v in sa if v['status'] == 'proved' and any(h.startswith('hdat') for h in v.get('named', [])))
                L.append('      proved equivalent on the whole state (FRes.state: also the memory outside the stack frames and '
                         'the globals, after a return, a trap or an exit): %s  (kernel only %d, with bv_decide %d; under a '
                         'data-segment hypothesis %d)' % (pct(cs['proved'], len(ks)), cs['kernel'], cs['bv'], nd))
                sw = {}
                for v in sk:
                    if v['status'] == 'not attempted':
                        w = re.sub(r'^(first|second) build: ', '', v.get('why', ''))
                        sw[w] = sw.get(w, 0) + 1
                L.append('          attempted, not proved: %d  (a case left open %d, Lean did not finish %d); not attempted: %d%s' % (
                    cs['residual'] + cs['failed'], cs['residual'], cs['failed'], len(sk) - len(sa),
                    '  (' + ', '.join('%s %d' % kv for kv in sorted(sw.items(), key=lambda kv: -kv[1])) + ')' if sw else ''))
        L.append('')
        L.append('%-34s %6s %8s %8s %8s %8s' % ('builds compared', 'pairs', 'no loop', 'proved', 'open', 'state'))
        rows = {}
        for p, e in ps:
            key = '%s %s' % (p['family'], p['cfg'])
            d = rows.setdefault(key, [0, 0, 0, 0, 0])
            d[0] += 1
            if e['kind'] == 'loop-free':
                d[1] += 1
                d[2] += e['status'] == 'proved'
                d[3] += e['status'] in ('residual', 'failed')
                d[4] += e.get('state', {}).get('status') == 'proved'
        for key in sorted(rows):
            L.append('%-34s %6d %8d %8d %8d %8d' % ((key,) + tuple(rows[key])))
        L.append('')
    L.append('%-22s %7s %9s %9s %8s %8s %8s %8s' % ('build', 'modules', 'functions', 'loop-free', 'tried', 'no trap', 'can trap', 'fuel ok'))
    rows = {}
    for m in mods:
        key = '%s %s' % (m['family'], m['cfg'])
        d = rows.setdefault(key, [0, 0, 0, 0, 0, 0, 0])
        d[0] += 1
        for f in m['functions'].values():
            d[1] += 1
            d[2] += f['kind'] == 'loop-free'
            if f['attempted']:
                d[3] += 1
                d[4] += f['no_trap']['status'] == 'proved'
                d[5] += f['no_trap']['status'] == 'residual'
                d[6] += f['terminates']['status'] == 'proved'
    tot = [0] * 7
    for key in sorted(rows):
        L.append('%-22s %7d %9d %9d %8d %8d %8d %8d' % ((key,) + tuple(rows[key])))
        tot = [a + b for a, b in zip(tot, rows[key])]
    L.append('%-22s %7d %9d %9d %8d %8d %8d %8d' % (('all',) + tuple(tot)))
    for m in mods:
        if m['error']:
            L.append('ERROR %s: %s' % (m['id'], m['error'][:200]))
    for p in pairs or []:
        if p['error']:
            L.append('ERROR %s / %s: %s' % (p['a'], p['b'], p['error'][:200]))
    return '\n'.join(L)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--split', required=True, choices=['dev', 'heldout', 'ood'])
    ap.add_argument('--track', default=None)
    ap.add_argument('--filter', default=None)
    ap.add_argument('--name', default=None)
    ap.add_argument('-j', type=int, default=2)
    ap.add_argument('--timeout', type=int, default=900)
    ap.add_argument('--no-pairs', action='store_true')
    ap.add_argument('--resummarize', action='store_true', help='write summary.txt again from results.json; runs nothing')
    ap.add_argument('--resume', action='store_true', help='skip modules and pairs finished by an earlier, interrupted run of the same name')
    a = ap.parse_args()
    man = json.load(open(os.path.join(ROOT, 'tracks', a.track, 'manifest.json') if a.track else os.path.join(ROOT, 'manifest.json')))
    mods = [m for m in man['modules'] if m['split'] == a.split]
    if a.filter:
        mods = [m for m in mods if re.search(a.filter, m['id'])]
    name = a.name or ('prove-' + a.split + '-' + time.strftime('%Y%m%d-%H%M%S'))
    outdir = os.path.join(ROOT, 'results', name)
    if a.resummarize:
        doc = json.load(open(os.path.join(outdir, 'results.json')))
        old = open(os.path.join(outdir, 'summary.txt')).read().rstrip('\n').split('\n')
        text = summarize(doc['modules'], doc['pairs'], '%s split%s, run %s, commit %s' % (
            doc['split'], ' of track ' + doc['track'] if doc.get('track') else '', name, doc['commit'][:7]))
        text += '\n' + old[-1] if old[-1].startswith('wall time') else ''
        open(os.path.join(outdir, 'summary.txt'), 'w').write(text + '\n')
        print(text)
        return
    os.makedirs(outdir, exist_ok=True)
    os.makedirs(GEN, exist_ok=True)
    rev = subprocess.run(['git', 'rev-parse', 'HEAD'], capture_output=True, text=True, cwd=TOP).stdout.strip()
    if a.split == 'heldout':
        log = os.path.join(ROOT, 'results', 'HELDOUT_TOUCHES.log')
        dirty = subprocess.run(['git', 'status', '--porcelain', 'wasm2lean', 'lean/Wasm2Lean'], capture_output=True, text=True, cwd=TOP).stdout.strip()
        with open(log, 'a') as f:
            f.write('%s run=%s commit=%s dirty=%s filter=%s modules=%d%s kind=properties\n' % (
                time.strftime('%Y-%m-%d %H:%M:%S'), name, rev, 'yes' if dirty else 'no', a.filter, len(mods),
                ' track=' + a.track if a.track else ''))
    t0 = time.time()
    keep, done = {}, [0]

    os.makedirs(os.path.join(outdir, 'done'), exist_ok=True)

    def cached(key, fn):
        f = os.path.join(outdir, 'done', re.sub(r'[^A-Za-z0-9]', '_', key) + '.pickle')
        if a.resume and os.path.exists(f):
            return pickle.load(open(f, 'rb')), True
        r = fn()
        pickle.dump(r, open(f + '.tmp', 'wb'))
        os.replace(f + '.tmp', f)
        return r, False

    def work(m):
        both, old = cached('m_' + m['id'], lambda: (lambda o: {'out': o, 'keep': keep.get(m['id'])})(eval_module(m, a.timeout, keep)))
        r = both['out']
        if old and both['keep'] is not None:
            keep[m['id']] = both['keep']
        done[0] += 1
        bad = [f for f, d in r['functions'].items() if d['attempted'] and
               (not d['tree'] or d['no_trap']['status'] == 'failed' or d['terminates']['status'] == 'failed')]
        bad += ['loop %s' % f for f, d in r['functions'].items()
                if d.get('loop', {}).get('attempted') and d['loop']['no_trap']['status'] == 'failed']
        if r['error'] or bad or not r['certified']:
            print('[%d/%d] %s  not derived: %s  %s %s' % (done[0], len(mods), r['id'], bad[:6], r['error'][:160],
                                                          r.get('first_error', '')[:200]), flush=True)
        elif done[0] % 20 == 0:
            print('[%d/%d] ... %.0fs' % (done[0], len(mods), time.time() - t0), flush=True)
        return r
    with ThreadPoolExecutor(max_workers=a.j) as ex:
        results = list(ex.map(work, mods))
    t1 = time.time()
    pairs = None
    if not a.no_pairs:
        progs = {}
        for m in mods:
            progs.setdefault((m['family'], m['prog']), []).append(m)
        todo = []
        for (fam, prog), ms in sorted(progs.items()):
            ms = sorted(ms, key=lambda m: m['cfg'])
            for i in range(len(ms)):
                for j in range(i + 1, len(ms)):
                    todo.append((prog, ms[i], ms[j]))
        done[0] = 0

        def work2(t):
            r, _ = cached('p_' + t[1]['id'] + '__' + t[2]['id'], lambda: eval_pair(t[0], t[1], t[2], keep, a.timeout))
            done[0] += 1
            bad = [e['label'] for e in r['pairs'] if e['status'] in ('residual', 'failed')]
            if r['error'] or bad:
                print('[pair %d/%d] %s / %s  not proved: %s  %s %s' % (done[0], len(todo), r['a'], r['b'], bad[:6], r['error'][:160],
                                                                     r.get('first_error', '')[:160]), flush=True)
            elif done[0] % 50 == 0:
                print('[pair %d/%d] ... %.0fs' % (done[0], len(todo), time.time() - t1), flush=True)
            return r
        with ThreadPoolExecutor(max_workers=a.j) as ex:
            pairs = list(ex.map(work2, todo))
    text = summarize(results, pairs, '%s split%s, run %s, commit %s' % (
        a.split, ' of track ' + a.track if a.track else '', name, rev[:7]))
    text += '\nwall time: %.0fs (modules %.0fs, pairs %.0fs)' % (time.time() - t0, t1 - t0, time.time() - t1)
    print(text)
    json.dump({'run': name, 'split': a.split, 'track': a.track, 'commit': rev, 'modules': results, 'pairs': pairs},
              open(os.path.join(outdir, 'results.json'), 'w'), indent=1)
    open(os.path.join(outdir, 'summary.txt'), 'w').write(text + '\n')


if __name__ == '__main__':
    main()
