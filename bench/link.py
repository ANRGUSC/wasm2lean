#!/usr/bin/env python3
"""Programs of several modules: the linking semantics against two reference runtimes,
and (with `eval`) every module lifted once with a kernel-checked link certificate.

  python3 bench/link.py run  [--split dev|heldout|all] [--filter RE]
  python3 bench/link.py eval --split dev --name NAME [-j N] [--lean-jobs N] [--resume] [--no-lift]

The track is bench/tracks/multi (see its build.py for the layout of a program and of
a case).  A case runs three times, each on a fresh instantiation of the program:

  model     lean/.lake/build/bin/w2llink: Wasm2Lean.Link (instantiation in order, imports
            bound to exports of earlier instances, calls between instances), the outside
            being the WASI model
  node      bench/link_node.mjs: V8 through the WebAssembly JavaScript API
  wasmtime  `wasmtime run --preload NAME=FILE ... [--invoke EXPORT] MAIN.wasm ARGS`

An item is one case of one build of a program.  It passes when the model agrees with
both runtimes: the same results or a trap for a call of an export, the same exit status,
output and files for a WASI command.
"""
import argparse, json, os, re, shutil, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor

ROOT = os.path.dirname(os.path.abspath(__file__))
TOP = os.path.dirname(ROOT)
sys.path.insert(0, TOP)
sys.path.insert(0, ROOT)
import wasi as W        # noqa: E402

MODEL = os.path.join(W.LEAN_DIR, '.lake', 'build', 'bin', 'w2llink')
NODE_RUNNER = os.path.join(ROOT, 'link_node.mjs')
GEN = W.GEN


def paths(entry):
    return [(m['name'], m['wasm'] if os.path.isabs(m['wasm']) else os.path.join(ROOT, m['wasm'])) for m in entry['modules']]


# ---------------------------------------------------------------- calls of an export

def model_invoke(mods, case, timeout, extra=()):
    cmd = [MODEL] + list(extra) + ['%s=%s' % m for m in mods] + ['--invoke', case['export']] + list(case['args'])
    p = W.run_limited(cmd, timeout)
    if p is None:
        return {'kind': 'timeout'}
    out = p.stdout.decode('utf8', 'replace').strip()
    if out.startswith('ok'):
        return {'kind': 'ok', 'vals': out.split()[1:]}
    if out in ('trap', 'instantiate: trap'):
        return {'kind': 'trap'}
    return {'kind': 'error', 'message': (out + ' ' + p.stderr.decode('utf8', 'replace'))[-300:] + ' rc=%d' % p.returncode}


def node_invoke(mods, cases, work, timeout):
    os.makedirs(work, exist_ok=True)
    spec = {'modules': [{'name': n, 'wasm': f} for n, f in mods], 'mode': 'invoke', 'cases': cases,
            'result': os.path.join(work, 'node.json')}
    json.dump(spec, open(os.path.join(work, 'node-spec.json'), 'w'))
    try:
        p = subprocess.run(['node', '--no-warnings', '--stack-size=8000', NODE_RUNNER, os.path.join(work, 'node-spec.json')],
                           capture_output=True, timeout=timeout, preexec_fn=W.big_stack)
        return json.load(open(spec['result']))
    except Exception as e:      # noqa
        return [{'kind': 'error', 'message': '%s: %s' % (type(e).__name__, str(e)[:200])} for _ in cases]


def signed(a):
    t, n = a.split(':')
    n, bits = int(n), 32 if t == 'i32' else 64
    return str(n - (1 << bits) if n >> (bits - 1) else n)


def wasmtime_invoke(mods, case, sig, timeout):
    cmd = [W.WASMTIME, 'run', '-W', 'unknown-imports-trap=y']
    for n, f in mods[:-1]:
        cmd += ['--preload', '%s=%s' % (n, f)]
    cmd += ['--invoke', case['export'], mods[-1][1]] + [signed(a) for a in case['args']]
    try:
        p = subprocess.run(cmd, capture_output=True, timeout=timeout)
    except subprocess.TimeoutExpired:
        return {'kind': 'timeout'}
    err = p.stderr.decode('utf8', 'replace')
    if p.returncode != 0:
        if 'wasm trap' in err or 'wasm backtrace' in err:
            return {'kind': 'trap'}
        return {'kind': 'error', 'message': err[-300:]}
    lines = p.stdout.decode().split()
    if len(lines) != len(sig):
        return {'kind': 'error', 'message': 'expected %d results, got %r' % (len(sig), lines)}
    return {'kind': 'ok', 'vals': ['%s:%d' % (t, int(v) % (1 << (32 if t == 'i32' else 64))) for t, v in zip(sig, lines)]}


def norm(r):
    return (r['kind'], tuple(r.get('vals') or ()) if r['kind'] == 'ok' else None)


def result_types(wasm):
    """export name -> list of result types, from the binary (wasmtime prints results without their types)"""
    from wasm2lean import wasmparse
    m = wasmparse.parse(open(wasm, 'rb').read())
    return {name.decode('utf8', 'replace'): [str(t) for t in m.func_type(idx)[1]] for (name, kind, idx) in m.exports if kind == 0}


# ---------------------------------------------------------------- WASI commands

def wasi_model(mods, case, work, timeout, strict=False):
    w, d = W.setup(work, 'model', case)
    o = os.path.join(w, 'out')
    cmd = [MODEL, '--stdin', os.path.join(w, 'stdin'), '--dir', d, '--out-dir', o, '--argv0', W.ARGV0,
           '--report', os.path.join(w, 'report.json')] + (['--strict'] if strict else [])
    for k, v in (case.get('env') or {}).items():
        cmd += ['--env', '%s=%s' % (k, v)]
    cmd += ['%s=%s' % m for m in mods] + ['--wasi', '--'] + list(case.get('args') or [])
    p = W.run_limited(cmd, timeout)
    if p is None:
        return {'status': 'timeout', 'code': None, 'stdout': '', 'stderr': '', 'files': {}}
    rep = {}
    try:
        rep = json.load(open(os.path.join(w, 'report.json')))
    except Exception:
        pass
    err, status, code = p.stderr, rep.get('status', 'crash rc=%d' % p.returncode), rep.get('code')
    if status == 'trap' and err.endswith(b'w2llink: wasm trap\n'):
        err = err[:-len(b'w2llink: wasm trap\n')]
    return {'status': status, 'code': code, 'stdout': p.stdout.hex(), 'stderr': err.hex(),
            'files': W.read_dir(o) if os.path.isdir(o) else {},
            'raw_stderr': (p.stdout[-200:] + p.stderr[-200:]).decode('utf8', 'replace') if status not in ('exit', 'trap') else ''}


def wasi_node(mods, case, work, timeout):
    w, d = W.setup(work, 'node', case)
    spec = {'modules': [{'name': n, 'wasm': f} for n, f in mods], 'mode': 'wasi',
            'args': [W.ARGV0] + list(case.get('args') or []), 'env': case.get('env') or {}, 'dir': d,
            'stdin': os.path.join(w, 'stdin'), 'stdout': os.path.join(w, 'stdout'), 'stderr': os.path.join(w, 'stderr'),
            'result': os.path.join(w, 'result.json')}
    json.dump(spec, open(os.path.join(w, 'spec.json'), 'w'))
    try:
        p = subprocess.run(['node', '--no-warnings', '--stack-size=8000', NODE_RUNNER, os.path.join(w, 'spec.json')],
                           capture_output=True, timeout=timeout, preexec_fn=W.big_stack)
    except subprocess.TimeoutExpired:
        return {'status': 'timeout', 'code': None, 'stdout': '', 'stderr': '', 'files': {}}
    try:
        res = json.load(open(spec['result']))
    except Exception:
        res = {'status': 'crash rc=%d %s' % (p.returncode, p.stderr[-200:].decode('utf8', 'replace')), 'code': None}
    rd = lambda f: open(f, 'rb').read().hex() if os.path.exists(f) else ''
    return {'status': res['status'], 'code': res.get('code'), 'stdout': rd(spec['stdout']), 'stderr': rd(spec['stderr']),
            'files': W.read_dir(d), 'message': res.get('message', '')}


def wasi_wasmtime(mods, case, work, timeout):
    w, d = W.setup(work, 'wasmtime', case)
    cmd = [W.WASMTIME, 'run', '--dir', d + '::/', '--argv0', W.ARGV0]
    for k, v in (case.get('env') or {}).items():
        cmd += ['--env', '%s=%s' % (k, v)]
    for n, f in mods[:-1]:
        cmd += ['--preload', '%s=%s' % (n, f)]
    cmd += [mods[-1][1]] + list(case.get('args') or [])
    try:
        p = subprocess.run(cmd, stdin=open(os.path.join(w, 'stdin'), 'rb'), capture_output=True, timeout=timeout)
    except subprocess.TimeoutExpired:
        return {'status': 'timeout', 'code': None, 'stdout': '', 'stderr': '', 'files': {}}
    err = p.stderr
    status, code = 'exit', p.returncode
    i = err.rfind(b'Error: failed to run main module')
    if i >= 0 and p.returncode != 0 and (b'wasm trap' in err[i:] or b'wasm backtrace' in err[i:] or b'error while executing' in err[i:]):
        status, code, err = 'trap', 134, err[:i]
    return {'status': status, 'code': code, 'stdout': p.stdout.hex(), 'stderr': err.hex(), 'files': W.read_dir(d)}


# ---------------------------------------------------------------- one build of a program

def run_entry(entry, work, timeout=120, model=True):
    """{case name: item}; item: diff (model agrees with both), refs_agree, why"""
    mods = paths(entry)
    cases = json.load(open(os.path.join(ROOT, entry['cases_file'])))
    items = {}
    if entry['mode'] == 'invoke':
        sigs = result_types(mods[-1][1])
        node = node_invoke(mods, cases, work, timeout)
        for c, rn in zip(cases, node):
            rw = wasmtime_invoke(mods, c, sigs.get(c['export'], []), timeout)
            it = {'refs_agree': norm(rn) == norm(rw), 'node': rn.get('kind'), 'wasmtime': rw.get('kind')}
            if not it['refs_agree']:
                it['why'] = 'references differ: node %s, wasmtime %s' % (json.dumps(rn)[:150], json.dumps(rw)[:150])
            if model:
                rm = model_invoke(mods, c, timeout)
                it.update(status=rm['kind'], vals=rm.get('vals'), model_node=norm(rm) == norm(rn), model_wasmtime=norm(rm) == norm(rw))
                it['diff'] = it['model_node'] and it['model_wasmtime']
                # the run reached an instruction without semantics (a tail call, an atomic, ...): the model says so
                it['unsupported'] = rm['kind'] == 'error' and rm.get('message', '').startswith('unsupported')
                if entry.get('split') == 'fuzz' and it['unsupported']:
                    it['skip'] = True        # random modules: such a run is skipped and counted, as in bench/run.py
                if not it['diff']:
                    it['why'] = 'model %s, node %s, wasmtime %s' % (json.dumps(rm)[:150], json.dumps(rn)[:120], json.dumps(rw)[:120])
            items[c['name']] = it
    else:
        for c in cases:
            cw = os.path.join(work, 'case_' + re.sub(r'\W', '_', c['name']))
            rn, rw = wasi_node(mods, c, cw, timeout), wasi_wasmtime(mods, c, cw, timeout)
            it = {'refs_agree': W.same(rn, rw), 'node': rn['status'], 'wasmtime': rw['status']}
            if not it['refs_agree']:
                it['why'] = 'references differ: node %s %s, wasmtime %s %s' % (rn['status'], rn['code'], rw['status'], rw['code'])
            if model:
                rm = wasi_model(mods, c, cw, timeout)
                diffs = W.compare({'model': rm, 'node': rn, 'wasmtime': rw})
                it.update(status=rm['status'], code=rm['code'], model_node=W.same(rm, rn), model_wasmtime=W.same(rm, rw), diff=not diffs)
                if diffs:
                    it['why'] = '; '.join(diffs)[:400]
            items[c['name']] = it
    return items


def load(split, filt):
    man = json.load(open(os.path.join(ROOT, 'tracks', 'multi', 'manifest.json')))
    es = [e for e in man['modules'] if split in ('all', e['split'])]
    if filt:
        es = [e for e in es if re.search(filt, e['id'])]
    return es


def cmd_run(a):
    es = load(a.split, a.filter)
    work = os.path.join('/tmp', 'w2l-link-run')
    tot = ok = refs = skip = 0
    with ThreadPoolExecutor(max_workers=getattr(a, 'j', 1) or 1) as ex:
        for e, items in zip(es, ex.map(lambda e: run_entry(e, os.path.join(work, re.sub(r'\W', '_', e['id'])), model=not a.refs_only), es)):
            for n, it in items.items():
                if it.get('skip'):
                    skip += 1
                    continue
                tot += 1
                refs += it['refs_agree']
                ok += bool(it.get('diff'))
                if not it['refs_agree'] or (not a.refs_only and not it['diff']):
                    print('DIFF %s %s: %s' % (e['id'], n, it.get('why')), flush=True)
    print('%s: %d items, references agree on %d%s%s' % (
        a.split, tot, refs, '' if a.refs_only else ', model agrees with both on %d' % ok,
        '; %d more runs reached an instruction without semantics on the model and are skipped' % skip if skip else ''))
    return 0 if (refs == tot and (a.refs_only or ok == tot)) else 1


def eval_entry(entry, outdir, timeout, lean_jobs, do_lift):
    """one build of a program: every module lifted once, the link certificate, the cases"""
    from wasm2lean import link as WL
    ns = 'L_' + re.sub(r'[^A-Za-z0-9]', '_', entry['id'])
    mods = paths(entry)
    res = {'id': entry['id'], 'split': entry.get('split'), 'family': entry['family'], 'cfg': entry['cfg'], 'prog': entry['prog'],
           'mode': entry['mode'], 'nmodules': len(mods), 'bytes': sum(os.path.getsize(f) for _, f in mods), 'items': {}, 'errors': []}
    work = os.path.join(outdir, 'work', ns)
    os.makedirs(work, exist_ok=True)
    lift_ok = cert_ok = link_ok = not do_lift
    if do_lift:
        try:
            t0 = time.time()
            r = WL.link_and_check(mods, os.path.join(GEN, 'link'), ns, jobs=lean_jobs, timeout=timeout)
            lk = r['link']
            lift_ok = all(m['lifted'] for m in r['modules'])
            mods_ok = all(m['cert'] for m in r['modules'])
            link_ok = bool(lk.get('ok'))
            merged = lk.get('merged') or []
            # certified: every module certified, the link certificate accepted, and every instance runs its lifted module
            cert_ok = lift_ok and mods_ok and link_ok and not merged
            res.update(functions=sum(m['functions'] for m in r['modules']), partial=sum(m['partial'] for m in r['modules']),
                       skipped=sum(m['skipped'] for m in r['modules']), equations=sum(m['equations'] for m in r['modules']),
                       modules_certified=sum(1 for m in r['modules'] if m['cert']), link_ok=link_ok, merged=merged,
                       link_theorems=lk.get('theorems', 0), link_axioms=(lk.get('audit') or {}).get('axioms'),
                       t_lean=time.time() - t0, t_link=lk.get('wall', 0),
                       imports=sum(len(it['funcs']) for it in (r['layout'] or {'insts': []})['insts']),
                       imports_bound=sum(1 for it in (r['layout'] or {'insts': []})['insts'] for t in it['funcs'] if t[0] == 'inst'),
                       shared=dict(mems=len((r['layout'] or {}).get('mems', [])), tables=len((r['layout'] or {}).get('tables', [])),
                                   globals=len((r['layout'] or {}).get('globals', []))),
                       own_tables=sum(1 for it in (r['layout'] or {'insts': []})['insts'] if it['priv']))
            open(os.path.join(work, 'lean.log'), 'w').write('\n'.join(m['out'] for m in r['modules']) + lk.get('out', ''))
            if not lift_ok:
                res['errors'].append('lift: %s' % ', '.join('%s partial %d skipped %d' % (m['name'], m['partial'], m['skipped'])
                                                            for m in r['modules'] if not m['lifted']))
            elif not mods_ok:
                res['errors'].append('lean: module(s) not certified: %s' % ', '.join(m['name'] for m in r['modules'] if not m['cert']))
            if 'error' in lk:
                res['errors'].append('link: ' + lk['error'])
            elif not link_ok:
                first = re.search(r'^.*error.*$', lk.get('out', ''), re.M)
                res['errors'].append('link certificate: %s' % (first.group(0)[:300] if first else 'rejected'))
            elif merged:
                res['errors'].append('instance(s) %s run a module with aliased globals merged: the lifted equations do not apply' % merged)
        except Exception as e:      # noqa
            res['errors'].append('lift: %s: %s' % (type(e).__name__, str(e)[:300]))
            lift_ok = cert_ok = False
    t0 = time.time()
    for n, it in run_entry(entry, work, timeout=min(timeout, 300)).items():
        it.update(lift=lift_ok, cert=cert_ok)
        res['items'][n] = it
    res['t_diff'] = time.time() - t0
    return res


def summarize(results, label, lifted=True):
    allitems = [(r, n, it) for r in results for n, it in r['items'].items()]
    items = [x for x in allitems if not x[2].get('skip')]
    tot = len(items)
    pct = lambda a, b=None: '%.2f%%' % (100.0 * a / (b if b is not None else tot)) if (b if b is not None else tot) else 'n/a'
    progs = {}
    for r in results:
        k = (r['family'], r['prog'])
        progs[k] = progs.get(k, True) and all(it['diff'] for it in r['items'].values())
    L = ['== %s ==' % label,
         'builds: %d   programs: %d   modules: %d   programs whose every run agrees with Node and wasmtime: %d' % (
             len(results), len(progs), sum(r['nmodules'] for r in results), sum(1 for v in progs.values() if v)),
         'items (build x case): %d' % tot]
    lift = sum(1 for _, _, it in items if it['lift'])
    cert = sum(1 for _, _, it in items if it['cert'])
    diff = sum(1 for _, _, it in items if it['diff'])
    ok = sum(1 for _, _, it in items if it['lift'] and it['cert'] and it['diff'])
    if lifted:
        L += ['  every module lifted completely                   %5d  %s' % (lift, pct(lift)),
              '  modules and link certificate kernel-certified    %5d  %s' % (cert, pct(cert))]
    L += ['  agree with both runtimes                         %5d  %s' % (diff, pct(diff))]
    if diff != tot:
        L += ['    the two runtimes agree with each other on %d; the model agrees with Node on %d, with wasmtime on %d' % (
            sum(1 for _, _, it in items if it.get('refs_agree')), sum(1 for _, _, it in items if it.get('model_node')),
            sum(1 for _, _, it in items if it.get('model_wasmtime')))]
    if lifted:
        L += ['  ALL THREE                                        %5d  %s' % (ok, pct(ok))]
    fams = {}
    for r, n, it in items:
        a = fams.setdefault((r['family'], r['cfg']), [0, 0])
        a[1] += 1
        a[0] += 1 if (it['lift'] and it['cert'] and it['diff']) else 0
    for k in sorted(fams):
        L.append('  %-5s %-6s %4d/%-4d' % (k[0], k[1], fams[k][0], fams[k][1]))
    if lifted:
        L.append('link certificates accepted by the kernel: %d of %d builds   (link theorems: %d)' % (
            sum(1 for r in results if r.get('link_ok')), len(results), sum(r.get('link_theorems', 0) for r in results)))
        L.append('modules certified: %d of %d   functions: %d   equations checked: %d' % (
            sum(r.get('modules_certified', 0) for r in results), sum(r['nmodules'] for r in results),
            sum(r.get('functions', 0) for r in results), sum(r.get('equations', 0) for r in results)))
        L.append('function imports: %d, of which %d are bound to another instance (one link equation each) and %d go outside' % (
            sum(r.get('imports', 0) for r in results), sum(r.get('imports_bound', 0) for r in results),
            sum(r.get('imports', 0) - r.get('imports_bound', 0) for r in results)))
        L.append('instances that keep a table of their own (frame contracts apply inside the program): %d of %d' % (
            sum(r.get('own_tables', 0) for r in results), sum(r['nmodules'] for r in results)))
        L.append('time: lean %.0fs (link files %.0fs)   differential runs %.0fs' % (
            sum(r.get('t_lean', 0) for r in results), sum(r.get('t_link', 0) for r in results), sum(r.get('t_diff', 0) for r in results)))
    if len(allitems) != tot:
        L.append('runs skipped because the model reached an instruction without semantics: %d' % (len(allitems) - tot))
    st = {}
    for _, _, it in items:
        st[it.get('status')] = st.get(it.get('status'), 0) + 1
    L.append('outcomes on the model: ' + ', '.join('%s %d' % kv for kv in sorted(st.items(), key=lambda kv: str(kv[0]))))
    for r, n, it in items:
        if not (it['lift'] and it['cert'] and it['diff']) and it.get('why'):
            L.append('  FAIL %s [%s] %s' % (r['id'], n, it.get('why', '')[:200]))
    for r in results:
        for e in r['errors']:
            L.append('  ERROR %s %s' % (r['id'], e[:300]))
    return '\n'.join(L)


def cmd_eval(a):
    es = load(a.split, a.filter)
    name = a.name or ('multi-%s-%s' % (a.split, time.strftime('%Y%m%d-%H%M%S')))
    outdir = os.path.join(ROOT, 'results', name)
    os.makedirs(os.path.join(outdir, 'done'), exist_ok=True)
    os.makedirs(os.path.join(GEN, 'link'), exist_ok=True)
    commit = subprocess.run(['git', '-C', TOP, 'rev-parse', '--short', 'HEAD'], capture_output=True, text=True).stdout.strip()
    if a.split == 'heldout':
        dirty = subprocess.run(['git', '-C', TOP, 'status', '--porcelain', '--untracked-files=no'], capture_output=True, text=True).stdout.strip()
        full = subprocess.run(['git', '-C', TOP, 'rev-parse', 'HEAD'], capture_output=True, text=True).stdout.strip()
        with open(os.path.join(ROOT, 'results', 'HELDOUT_TOUCHES.log'), 'a') as f:
            f.write('%s run=%s commit=%s dirty=%s filter=%s modules=%d track=multi%s%s\n' % (
                time.strftime('%Y-%m-%d %H:%M:%S'), name, full, 'yes' if dirty else 'no', a.filter, len(es),
                ' lift=no' if a.no_lift else '', ' resume=yes' if a.resume else ''))
    t0 = time.time()
    results = []

    def one(e):
        keep = os.path.join(outdir, 'done', re.sub(r'[^A-Za-z0-9]', '_', e['id']) + '.json')
        if a.resume and os.path.exists(keep):
            return json.load(open(keep))
        r = eval_entry(e, outdir, a.timeout, a.lean_jobs, not a.no_lift)
        json.dump(r, open(keep, 'w'))
        return r
    with ThreadPoolExecutor(max_workers=a.j) as ex:
        for i, r in enumerate(ex.map(one, es)):
            results.append(r)
            ok = not r['errors'] and all(it['lift'] and it['cert'] and it['diff'] for it in r['items'].values() if not it.get('skip'))
            print('[%d/%d] %s %s  %s' % (i + 1, len(es), 'ok  ' if ok else 'FAIL', r['id'],
                                         '' if ok else '; '.join(r['errors'] + [it.get('why', '') for it in r['items'].values() if it.get('why')])[:300]),
                  flush=True)
    json.dump({'commit': commit, 'results': results}, open(os.path.join(outdir, 'results.json'), 'w'), indent=1)
    s = summarize(results, 'multi %s, run %s, commit %s' % (a.split, name, commit), lifted=not a.no_lift)
    s += '\nwall time: %.0fs' % (time.time() - t0)
    open(os.path.join(outdir, 'summary.txt'), 'w').write(s + '\n')
    print(s)


def main():
    ap = argparse.ArgumentParser()
    sub = ap.add_subparsers(dest='cmd', required=True)
    r = sub.add_parser('run')
    r.add_argument('--split', default='dev', choices=['dev', 'heldout', 'all'])
    r.add_argument('--filter')
    r.add_argument('--refs-only', action='store_true', help='Node against wasmtime only (used before the split was frozen)')
    r.add_argument('--manifest')
    r.add_argument('-j', type=int, default=1)
    e = sub.add_parser('eval')
    e.add_argument('--split', choices=['dev', 'heldout'])
    e.add_argument('--filter', default=None)
    e.add_argument('--name', default=None)
    e.add_argument('-j', type=int, default=2)
    e.add_argument('--lean-jobs', type=int, default=1)
    e.add_argument('--timeout', type=int, default=3600)
    e.add_argument('--no-lift', action='store_true')
    e.add_argument('--resume', action='store_true')
    e.add_argument('--manifest')
    a = ap.parse_args()
    if a.manifest:
        global load
        man = json.load(open(a.manifest))
        load = lambda split, filt: [e for e in man['modules'] if not filt or re.search(filt, e['id'])]
        a.split = man.get('track', 'all')
    if a.cmd == 'run':
        sys.exit(cmd_run(a))
    cmd_eval(a)


if __name__ == '__main__':
    main()
