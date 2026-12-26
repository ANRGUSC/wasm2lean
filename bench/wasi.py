#!/usr/bin/env python3
"""WASI preview 1: differential testing of the model, and the WASI benchmark track.

  python3 bench/wasi.py run prog.wasm [--case case.json] [-v]
  python3 bench/wasi.py eval --split dev|heldout [--filter RE] [--name RUN] [-j N] [--no-lift]
  python3 bench/wasi.py eval --dir DIR --name RUN            every *.wasm of DIR, cases from *.json next to it

`run` executes one program three times: on the reference semantics with the WASI
model (lean/WasiMain.lean), under Node's `node:wasi` and under wasmtime, with the same
arguments, environment, standard input and files, and compares what can be observed:
exit status or trap, standard output, standard error, and the files left behind.

`eval` does this for every program of the track and every case of the program, and
also lifts and certifies every module.  An *item* is one (module, case) pair.  It
passes when the module was lifted completely, the decode certificate and every
equation were accepted by the kernel with a clean audit, and the three runs agree.
With --no-lift, only runtime agreement is scored. The lift and cert fields are null.
Use a new run name for fresh evaluations. --resume accepts checked checkpoints
only for the same commit, runner, budgets, runtime binaries and input cases.

A case is {"name", "args": [...], "env": {...}, "stdin": "text", "stdin_hex": "..",
"files": {"name": "text"}}; every field is optional.
"""
import argparse, hashlib, json, os, re, shutil, subprocess, sys, time, resource, tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

ROOT = os.path.dirname(os.path.abspath(__file__))
TOP = os.path.dirname(ROOT)
sys.path.insert(0, TOP)
sys.path.insert(0, ROOT)
import live                                                          # noqa: E402

LEAN_DIR = os.path.join(TOP, 'lean')
MODEL = os.path.join(LEAN_DIR, '.lake', 'build', 'bin', 'w2lwasi')
NODE_RUNNER = os.path.join(ROOT, 'wasi_node.mjs')
def _find_wasmtime():
    # $WASMTIME, then tools/wasmtime (tools/fetch_wasi_tools.sh puts it there), then the PATH
    cands = [os.environ.get('WASMTIME'), os.path.join(os.path.dirname(ROOT), 'tools', 'wasmtime', 'wasmtime'),
             shutil.which('wasmtime'), '/home/user/dl/wasmtime/wasmtime']
    for c in cands:
        if c and os.path.exists(c):
            return c
    return 'wasmtime'


WASMTIME = _find_wasmtime()
GEN = os.path.join(LEAN_DIR, 'Generated')
ARGV0 = 'prog'


MODEL_RSS_MB = 4096
BASE = False            # --base: the model of 34 functions (Wasi.host) instead of all 46 (WasiFull.host)


def big_stack():
    # the native stack of the direct-style interpreter is as deep as the Wasm call stack
    try:
        resource.setrlimit(resource.RLIMIT_STACK, (1 << 30, 1 << 30))
    except Exception:
        pass


unlimited_stack = big_stack


class Done:
    def __init__(self, rc, out, err):
        self.returncode, self.stdout, self.stderr = rc, out, err


def run_limited(cmd, timeout, rss_mb=MODEL_RSS_MB):
    """Run the model with a bound on its resident memory (a watchdog; an address-space limit
    would stop the Lean runtime from starting).  None on timeout; return code -9 when killed."""
    of, ef = tempfile.TemporaryFile(), tempfile.TemporaryFile()
    p = subprocess.Popen(cmd, stdout=of, stderr=ef, stdin=subprocess.DEVNULL, preexec_fn=big_stack)
    t0 = time.time()
    while p.poll() is None:
        if time.time() - t0 > timeout:
            p.kill()
            p.wait()
            return None
        try:
            with open('/proc/%d/statm' % p.pid) as f:
                if int(f.read().split()[1]) * 4096 > rss_mb * (1 << 20):
                    p.kill()
        except Exception:
            pass
        time.sleep(0.01)
    of.seek(0)
    ef.seek(0)
    return Done(p.returncode, of.read(), ef.read())


def read_dir(d):
    """the files below d (relative path -> contents) and its directories (path/ -> '')"""
    out = {}
    for base, dirs, files in os.walk(d):
        rel = os.path.relpath(base, d)
        for x in dirs:
            out[os.path.normpath(os.path.join(rel, x)) + '/'] = ''
        for f in files:
            q = os.path.join(base, f)
            if os.path.islink(q):       # a link a program left behind, possibly dangling: its target, not contents
                out[os.path.normpath(os.path.join(rel, f)) + '@'] = os.readlink(q).encode().hex()
            else:
                out[os.path.normpath(os.path.join(rel, f))] = Path(q).read_bytes().hex()
    return dict(sorted(out.items()))


def setup(work, rt, case):
    w = os.path.join(work, rt)
    shutil.rmtree(w, ignore_errors=True)
    d = os.path.join(w, 'dir')
    if case.get('root'):          # a fixture directory, copied for every run
        shutil.copytree(case['root'], d, symlinks=True)
    else:
        os.makedirs(d)
    for name, text in (case.get('files') or {}).items():
        os.makedirs(os.path.dirname(os.path.join(d, name)), exist_ok=True)
        open(os.path.join(d, name), 'wb').write(text.encode('utf8'))
    data = bytes.fromhex(case['stdin_hex']) if 'stdin_hex' in case else (case.get('stdin') or '').encode('utf8')
    open(os.path.join(w, 'stdin'), 'wb').write(data)
    return w, d


def run_model(wasm, case, work, timeout, strict=False, indexed=False):
    mode = 'model-indexed' if indexed else 'model'
    w, d = setup(work, mode + ('-strict' if strict else ''), case)
    o = os.path.join(w, 'out')
    cmd = [MODEL, '--stdin', os.path.join(w, 'stdin'), '--dir', d, '--out-dir', o, '--argv0', ARGV0,
           '--report', os.path.join(w, 'report.json')] + (['--strict'] if strict else []) + (['--indexed'] if indexed else []) + (['--base'] if BASE else [])
    for k, v in (case.get('env') or {}).items():
        cmd += ['--env', '%s=%s' % (k, v)]
    cmd += ['--', wasm] + list(case.get('args') or [])
    p = run_limited(cmd, timeout)
    if p is None:
        return {'status': 'timeout', 'code': None, 'stdout': '', 'stderr': '', 'files': {}}
    rep = {}
    try:
        rep = json.load(open(os.path.join(w, 'report.json')))
    except Exception:
        pass
    err = p.stderr
    if rep.get('status') == 'trap' and err.endswith(b'w2lwasi: wasm trap\n'):
        err = err[:-len(b'w2lwasi: wasm trap\n')]
    return {'status': rep.get('status', 'crash rc=%d' % p.returncode), 'code': rep.get('code'),
            'stdout': p.stdout.hex(), 'stderr': err.hex(), 'files': read_dir(o) if os.path.isdir(o) else {},
            'report': rep, 'raw_stderr': p.stderr[-300:].decode('utf8', 'replace') if rep.get('status') not in ('exit', 'trap') else ''}


def run_node(wasm, case, work, timeout):
    w, d = setup(work, 'node', case)
    cfg = {'args': [ARGV0] + list(case.get('args') or []), 'env': case.get('env') or {}, 'dir': d,
           'stdin': os.path.join(w, 'stdin'), 'stdout': os.path.join(w, 'stdout'), 'stderr': os.path.join(w, 'stderr'),
           'result': os.path.join(w, 'result.json')}
    json.dump(cfg, open(os.path.join(w, 'cfg.json'), 'w'))
    try:
        p = subprocess.run(['node', '--no-warnings', '--stack-size=8000', NODE_RUNNER, wasm, os.path.join(w, 'cfg.json')],
                           capture_output=True, timeout=timeout, preexec_fn=unlimited_stack)
    except subprocess.TimeoutExpired:
        return {'status': 'timeout', 'code': None, 'stdout': '', 'stderr': '', 'files': {}}
    try:
        res = json.load(open(cfg['result']))
    except Exception:
        res = {'status': 'crash rc=%d %s' % (p.returncode, p.stderr[-200:].decode('utf8', 'replace')), 'code': None}
    rd = lambda f: open(f, 'rb').read().hex() if os.path.exists(f) else ''
    return {'status': res['status'], 'code': res.get('code'), 'stdout': rd(cfg['stdout']), 'stderr': rd(cfg['stderr']),
            'files': read_dir(d), 'message': res.get('message', '')}


def run_wasmtime(wasm, case, work, timeout):
    w, d = setup(work, 'wasmtime', case)
    cmd = [WASMTIME, 'run', '--dir', d + '::/', '--argv0', ARGV0]
    for k, v in (case.get('env') or {}).items():
        cmd += ['--env', '%s=%s' % (k, v)]
    cmd += [wasm] + list(case.get('args') or [])
    try:
        p = subprocess.run(cmd, stdin=open(os.path.join(w, 'stdin'), 'rb'), capture_output=True, timeout=timeout)
    except subprocess.TimeoutExpired:
        return {'status': 'timeout', 'code': None, 'stdout': '', 'stderr': '', 'files': {}}
    err = p.stderr
    status, code = 'exit', p.returncode
    # a trap: wasmtime reports it on standard error (after what the program wrote) and exits with 134
    i = err.rfind(b'Error: failed to run main module')
    if i >= 0 and p.returncode not in (0,) and (b'wasm trap' in err[i:] or b'wasm backtrace' in err[i:] or b'error while executing' in err[i:]):
        status, code, err = 'trap', 134, err[:i]
    return {'status': status, 'code': code, 'stdout': p.stdout.hex(), 'stderr': err.hex(), 'files': read_dir(d)}


RUNTIMES = (('model', run_model), ('node', run_node), ('wasmtime', run_wasmtime))


def compare(rs):
    """rs: {runtime: result}.  Returns a list of differences (empty: the three runs agree)."""
    m = rs['model']
    out = []
    for rt in ('node', 'wasmtime'):
        r = rs[rt]
        if m['status'] != r['status']:
            out.append('%s: status %s, model %s' % (rt, r['status'], m['status']))
            continue
        if m['status'] == 'exit' and m['code'] != r['code']:
            out.append('%s: exit code %s, model %s' % (rt, r['code'], m['code']))
        for k in ('stdout', 'stderr'):
            if m[k] != r[k]:
                out.append('%s: %s differs (%d bytes, model %d)' % (rt, k, len(r[k]) // 2, len(m[k]) // 2))
        if m['files'] != r['files']:
            out.append('%s: files differ (%s, model %s)' % (rt, sorted(r['files']), sorted(m['files'])))
    if m['status'] not in ('exit', 'trap'):
        out.insert(0, 'model: %s %s' % (m['status'], m.get('raw_stderr', '').strip()[-160:]))
    return out


def same(a, b):
    return (a['status'], a['code'] if a['status'] == 'exit' else None, a['stdout'], a['stderr'], a['files']) == \
           (b['status'], b['code'] if b['status'] == 'exit' else None, b['stdout'], b['stderr'], b['files'])


def meets(r, exp):
    """the expectation a published test states for itself: exit code, and output when given"""
    if r['status'] != 'exit' or r['code'] != exp.get('exit_code', 0):
        return False
    for k in ('stdout', 'stderr'):
        if exp.get(k) is not None and bytes.fromhex(r[k]).decode('utf8', 'replace') != exp[k]:
            return False
    return True


RUN_TIMEOUT = 120      # seconds per run of a case, for each of the three; --run-timeout


def run_case(wasm, case, work, timeout=120, *, indexed=False):
    rs = {rt: fn(wasm, case, work, timeout, **({"indexed": True} if indexed and rt == "model" else {}))
          for rt, fn in RUNTIMES}
    return rs, compare(rs)


def divergent(a):
    """The programs on which the reference runtimes disagree with each other
    (bench/tracks/wasi/divergent): the model run leniently against Node, strictly against wasmtime."""
    d = os.path.join(ROOT, 'tracks', 'wasi', 'divergent')
    out = os.path.join(ROOT, 'build', 'wasi', 'divergent')
    os.makedirs(out, exist_ok=True)
    lines, bad = [], 0
    for f in sorted(os.listdir(d)):
        if not f.endswith('.wat'):
            continue
        wasm = os.path.join(out, f[:-4] + '.wasm')
        live.wat2wasm(Path(d, f).read_text(), wasm)
        with tempfile.TemporaryDirectory() as work:
            case = {'name': 'default'}
            rs = {'model': run_model(wasm, case, work, 60), 'model-strict': run_model(wasm, case, work, 60, strict=True),
                  'node': run_node(wasm, case, work, 60), 'wasmtime': run_wasmtime(wasm, case, work, 60)}
        key = lambda r: (r['status'], r['code'] if r['status'] == 'exit' else None, r['stdout'], r['stderr'], r['files'])
        ok1, ok2 = key(rs['model']) == key(rs['node']), key(rs['model-strict']) == key(rs['wasmtime'])
        refsame = key(rs['node']) == key(rs['wasmtime'])
        bad += (not ok1) + (not ok2)
        lines.append('%-18s node: %-8s model: %-8s %s   wasmtime: %-8s model --strict: %-8s %s%s' % (
            f[:-4], '%s %s' % (rs['node']['status'], rs['node']['code']), '%s %s' % (rs['model']['status'], rs['model']['code']),
            'agree ' if ok1 else 'DIFFER', '%s %s' % (rs['wasmtime']['status'], rs['wasmtime']['code']),
            '%s %s' % (rs['model-strict']['status'], rs['model-strict']['code']), 'agree ' if ok2 else 'DIFFER',
            '   (the two runtimes agree here)' if refsame else ''))
    txt = '\n'.join(lines) + '\n%d programs, %d disagreements with the runtime of the same kind\n' % (len(lines), bad)
    print(txt, end='')
    if a.name:
        od = os.path.join(ROOT, 'results', a.name)
        os.makedirs(od, exist_ok=True)
        open(os.path.join(od, 'summary.txt'), 'w').write(txt)
    sys.exit(1 if bad else 0)


def cases_of(mod):
    cs = mod.get('cases')
    if cs is None and mod.get('cases_file'):
        cs = json.loads((Path(ROOT) / mod['cases_file']).read_bytes())
    if cs is None:
        return [{'name': 'default'}]
    names = [case.get('name', 'default') for case in cs]
    if not names or len(set(names)) != len(names):
        raise ValueError(f"empty or duplicate cases for {mod['id']}")
    return cs


def case_digest(cases):
    """Bind evidence to ordered guest inputs, including the preopen's initial tree."""
    inputs = []
    for case in cases:
        case = dict(case)
        if case.get('root'):
            root = Path(case['root'])
            if not root.is_dir():
                raise ValueError(f"missing WASI fixture: {root}")
            case['root'] = read_dir(root)
        inputs.append(case)
    # Object insertion order is meaningful for environment variables and files.
    return hashlib.sha256(json.dumps(inputs, separators=(',', ':')).encode()).hexdigest()


def evidence_key(mod):
    return re.sub(r'[^A-Za-z0-9]', '_', mod['id'])


def validate_cached(old, mod, identity):
    """Fail closed on a different executable, guest input, proof mode or runner."""
    cases = cases_of(mod)
    expected = {'id': mod['id'], 'runner': identity['runner'], 'run_timeout': identity['run_timeout'],
                'sha256': hashlib.sha256((Path(ROOT) / mod['wasm']).read_bytes()).hexdigest(),
                'cases_sha256': case_digest(cases), 'lift_requested': identity['lift']}
    if (any(old.get(k) != v for k, v in expected.items())
            or set(old['items']) != {case.get('name', 'default') for case in cases}):
        raise ValueError(f"mismatched WASI evidence for {mod['id']}")


def item_passes(item, lifted):
    return item['diff'] is True and (not lifted or (item['lift'] is True and item['cert'] is True))


def runner_name(indexed):
    return ('indexed' if indexed else 'direct') + ('-base' if BASE else '')


def eval_module(mod, outdir, timeout, lean_jobs, do_lift, *, indexed=False):
    from wasm2lean.lift import ModuleLifter
    from wasm2lean import check
    mid = mod['id']
    ns = 'B_' + evidence_key(mod)
    cases = cases_of(mod)
    wasm = mod['wasm'] if os.path.isabs(mod['wasm']) else os.path.join(ROOT, mod['wasm'])
    data = Path(wasm).read_bytes()
    res = {'id': mid, 'split': mod.get('split'), 'family': mod['family'], 'cfg': mod['cfg'], 'prog': mod['prog'],
           'bytes': len(data), 'sha256': hashlib.sha256(data).hexdigest(),
           'runner': runner_name(indexed), 'run_timeout': RUN_TIMEOUT,
           'cases_sha256': case_digest(cases), 'lift_requested': do_lift,
           'items': {}, 'errors': []}
    work = os.path.join(outdir, 'work', ns)
    os.makedirs(work, exist_ok=True)
    # null means unattempted. A differential-only run cannot certify a module.
    lift_ok = cert_ok = None
    if do_lift:
        try:
            ml = ModuleLifter(data, ns)
            ck = check.check(ml, GEN, jobs=lean_jobs, timeout=timeout)
            rep = ml.report
            badf, decode_ok, other = check.classify(ck['bad'])
            timed_out = ck['timed_out']
            partial = [k for k, v in rep['functions'].items() if v['partial']]
            skipped = list(rep['skipped'])
            audit_ok = check.audit_clean(ck['audit'])
            lift_ok = not partial and not skipped
            cert_ok = ck['ok'] is True and lift_ok and decode_ok and not other and not timed_out and audit_ok and not badf
            fr = rep.get('frame') or {}
            res.update(functions=len(rep['functions']) + len(skipped), partial=len(partial), skipped=len(skipped),
                       equations=rep['equations'], instrs=sum(f['instrs'] for f in rep['functions'].values()),
                       t_lift=ck['t_lift'], t_lean=ck['wall'], cpu_lean=ck['cpu'], rss_mb=ck['rss_mb'], files=len(ck['files']),
                       lean_bytes=ck['lean_bytes'], frame_functions=fr.get('functions', 0),
                       frame_framed=fr.get('framed', 0) if cert_ok else 0, frame_kinds=fr.get('kinds', {}) if cert_ok else {},
                       wasi_functions=(fr.get('wasi') or {}).get('functions', 0),
                       wasi_framed=(fr.get('wasi') or {}).get('framed', 0) if cert_ok else 0,
                       wasi_kinds=(fr.get('wasi') or {}).get('kinds', {}) if cert_ok else {},
                       host=fr.get('host') if cert_ok else None)
            (Path(work) / 'lean.log').write_text(ck['out'])
            if not cert_ok:
                first = re.search(r'^.*error.*$', ck['out'], re.M)
                if first:
                    reason = first.group(0)[:300]
                elif timed_out:
                    reason = 'timeout'
                elif not lift_ok:
                    reason = f'partial {len(partial)} skipped {len(skipped)}'
                elif not audit_ok:
                    reason = 'missing or unclean kernel audit'
                else:
                    reason = 'checker failed'
                res['errors'].append('lean: ' + reason)
        except Exception as e:      # noqa
            res['errors'].append('lift: %s: %s' % (type(e).__name__, str(e)[:300]))
            lift_ok = cert_ok = False
    t0 = time.time()
    for case in cases:
        rs, diffs = run_case(wasm, case, os.path.join(work, 'case_' + re.sub(r'\W', '_', case.get('name', 'default'))),
                            RUN_TIMEOUT, indexed=indexed)
        m = rs['model']
        it = {'lift': lift_ok, 'cert': cert_ok, 'diff': not diffs, 'status': m['status'], 'code': m['code'],
              'refs_agree': same(rs['node'], rs['wasmtime']), 'model_node': same(m, rs['node']),
              'model_wasmtime': same(m, rs['wasmtime']),
              'host_calls': (m.get('report') or {}).get('host_calls'), 'faults': (m.get('report') or {}).get('faults'),
              'calls': (m.get('report') or {}).get('calls')}
        if case.get('expect'):
            it['expect'] = {rt: meets(rs[rt], case['expect']) for rt in rs}
        if diffs:
            it['why'] = '; '.join(diffs)[:400]
        res['items'][case.get('name', 'default')] = it
    res['t_diff'] = time.time() - t0
    return res


def summarize(results, label, lifted=True):
    items = [(r, n, it) for r in results for n, it in r['items'].items()]
    tot = len(items)
    pct = (lambda a, b=None: '%.2f%%' % (100.0 * a / (b if b is not None else tot)) if (b if b is not None else tot) else 'n/a')
    lift = sum(1 for _, _, it in items if it['lift'])
    cert = sum(1 for _, _, it in items if it['cert'])
    diff = sum(1 for _, _, it in items if it['diff'])
    ok = sum(1 for _, _, it in items if item_passes(it, lifted))
    progs = {}
    for r in results:
        p = progs.setdefault((r['family'], r['prog']), True)
        progs[(r['family'], r['prog'])] = p and all(it['diff'] for it in r['items'].values())
    L = ['== %s ==' % label,
         'modules: %d   programs: %d   programs whose every run agrees with Node and wasmtime: %d' % (
             len(results), len(progs), sum(1 for v in progs.values() if v)),
         'items (module x case): %d' % tot]
    if lifted:
        L += ['  lifted completely        %5d  %s' % (lift, pct(lift)),
              '  kernel-certified         %5d  %s' % (cert, pct(cert))]
    else:
        L.append('  differential only: lifting and kernel certification skipped')
    L += ['  agree with both runtimes %5d  %s' % (diff, pct(diff))]
    if any('refs_agree' in it for _, _, it in items) and diff != tot:
        ra = sum(1 for _, _, it in items if it.get('refs_agree'))
        L += ['    the two runtimes agree with each other on %d; the model agrees with Node on %d, with wasmtime on %d' % (
            ra, sum(1 for _, _, it in items if it.get('model_node')), sum(1 for _, _, it in items if it.get('model_wasmtime')))]
    ex = [it['expect'] for _, _, it in items if it.get('expect')]
    if ex:
        L += ['  the expectation the test states for itself (exit code, output) is met by: ' +
              ', '.join('%s %d' % (rt, sum(1 for e in ex if e.get(rt))) for rt in ('model', 'node', 'wasmtime')) + '  of %d' % len(ex)]
    if lifted:
        L += ['  ALL THREE                %5d  %s' % (ok, pct(ok))]
    fams = {}
    for r, n, it in items:
        a = fams.setdefault((r['family'], r['cfg']), [0, 0])
        a[1] += 1
        a[0] += int(item_passes(it, lifted))
    for k in sorted(fams):
        L.append('  %-5s %-22s %4d/%-4d' % (k[0], k[1], fams[k][0], fams[k][1]))
    if lifted:
        nf = sum(r.get('functions', 0) for r in results)
        L.append('functions: %d   equations checked: %d   wasm instructions lifted: %d' % (
            nf, sum(r.get('equations', 0) for r in results), sum(r.get('instrs', 0) for r in results)))
        ff = sum(r.get('frame_functions', 0) for r in results)
        if ff:
            fd = sum(r.get('frame_framed', 0) for r in results)
            L.append('frame contracts, nothing assumed about the imports (effect other than "anything"): %d of %d functions  %.2f%%' % (fd, ff, 100.0 * fd / ff))
        wf = sum(r.get('wasi_functions', 0) for r in results)
        if wf:
            wd = sum(r.get('wasi_framed', 0) for r in results)
            kinds = {}
            for r in results:
                for k, v in (r.get('wasi_kinds') or {}).items():
                    kinds[k] = kinds.get(k, 0) + v
            L.append('frame contracts for every host that satisfies the WASI interface contract: %d of %d functions  %.2f%%   [%s]' % (
                wd, wf, 100.0 * wd / wf, ', '.join('%s %d' % kv for kv in sorted(kinds.items()))))
        hosts = [r['host'] for r in results if r.get('host')]
        if hosts:
            ne = sum(len(h['exports']) for h in hosts)
            pairs = sum(len(e['may_call']) + len(e['never_calls']) for h in hosts for e in h['exports'].values())
            never = sum(len(e['never_calls']) for h in hosts for e in h['exports'].values())
            L.append('host-interaction report: %d exported functions; of %d (export, import) pairs, %d are proved "never called"' % (ne, pairs, never))
        L.append('time: lean %.0fs (cpu %.0fs)   differential runs %.0fs' % (
            sum(r.get('t_lean', 0) for r in results), sum(r.get('cpu_lean', 0) for r in results), sum(r.get('t_diff', 0) for r in results)))
    st = {}
    for _, _, it in items:
        st[it['status']] = st.get(it['status'], 0) + 1
    L.append('outcomes on the model: ' + ', '.join('%s %d' % kv for kv in sorted(st.items())))
    L.append('host calls on the model: %d   calls that were given a pointer out of bounds: %d' % (
        sum(it.get('host_calls') or 0 for _, _, it in items), sum(it.get('faults') or 0 for _, _, it in items)))
    bad = [(r['id'], n, it.get('why', '')) for r, n, it in items if not item_passes(it, lifted)]
    for b in bad[:60]:
        L.append('  FAIL %s [%s] %s' % b)
    for r in results:
        for e in r['errors']:
            L.append('  ERROR %s %s' % (r['id'], e[:300]))
    return '\n'.join(L)


def main():
    ap = argparse.ArgumentParser()
    sub = ap.add_subparsers(dest='cmd', required=True)
    r = sub.add_parser('run')
    r.add_argument('wasm')
    r.add_argument('--case', default=None)
    r.add_argument('-v', action='store_true')
    r.add_argument('--indexed', action='store_true', help='compare the optional indexed model runner')
    r.add_argument('--base', action='store_true', help='the model of 34 functions that theorems about commands name, not the full one')
    r.add_argument('args', nargs='*')
    e = sub.add_parser('eval')
    e.add_argument('--split', choices=['dev', 'heldout'])
    e.add_argument('--track', default='wasi')
    e.add_argument('--dir', default=None)
    e.add_argument('--filter', default=None)
    e.add_argument('--name', default=None)
    e.add_argument('-j', type=int, default=2)
    e.add_argument('--lean-jobs', type=int, default=1)
    e.add_argument('--timeout', type=int, default=3600)
    e.add_argument('--run-timeout', type=int, default=120, help='seconds per run of a case (default 120; say so next to a number obtained with another value)')
    e.add_argument('--no-lift', action='store_true')
    e.add_argument('--resume', action='store_true')
    e.add_argument('--indexed', action='store_true', help='compare the optional indexed model runner')
    e.add_argument('--base', action='store_true', help='the model of 34 functions that theorems about commands name, not the full one')
    dv = sub.add_parser('divergent')
    dv.add_argument('--name', default=None)
    a = ap.parse_args()
    global RUN_TIMEOUT, BASE
    BASE = getattr(a, 'base', False)
    if getattr(a, 'run_timeout', None):
        RUN_TIMEOUT = a.run_timeout
    if a.cmd == 'divergent':
        divergent(a)
    if a.cmd == 'run':
        case = json.load(open(a.case)) if a.case else {'name': 'cli', 'args': a.args}
        cases = case if isinstance(case, list) else [case]
        bad = 0
        for c in cases:
            with tempfile.TemporaryDirectory() as work:
                rs, diffs = run_case(os.path.abspath(a.wasm), c, work, indexed=a.indexed)
            print('%-20s %s' % (c.get('name', 'case'), 'agree: %s %s, %d bytes of output' % (
                rs['model']['status'], rs['model']['code'], len(rs['model']['stdout']) // 2) if not diffs else 'DIFFER: ' + '; '.join(diffs)))
            if a.v or diffs:
                for rt in rs:
                    print('  %-9s %s %s stdout=%r stderr=%r files=%s' % (
                        rt, rs[rt]['status'], rs[rt]['code'], bytes.fromhex(rs[rt]['stdout'])[:300],
                        bytes.fromhex(rs[rt]['stderr'])[:300], sorted(rs[rt]['files'])))
            bad += bool(diffs)
        sys.exit(1 if bad else 0)
    # eval
    if a.dir:
        mods = []
        for f in sorted(os.listdir(a.dir)):
            if f.endswith('.wasm'):
                cj = os.path.join(a.dir, f[:-5] + '.cases.json')
                mods.append({'id': 'ood/' + f[:-5], 'family': f.split('__')[0] if '__' in f else 'ood', 'cfg': 'as-published',
                             'prog': f[:-5], 'split': 'ood',
                             'wasm': os.path.join(os.path.abspath(a.dir), f),
                             'cases': [dict(c, root=os.path.join(os.path.abspath(a.dir), c['root'])) if c.get('root') else c
                                       for c in json.load(open(cj))] if os.path.exists(cj) else None})
        label = 'ood'
    else:
        man = json.load(open(os.path.join(ROOT, 'tracks', a.track, 'manifest.json')))
        mods = [m for m in man['modules'] if m['split'] == a.split]
        label = a.split
    if a.filter:
        mods = [m for m in mods if re.search(a.filter, m['id'])]
    if not mods:
        ap.error('no WASI modules selected')
    if len({evidence_key(m) for m in mods}) != len(mods):
        ap.error('WASI module names collide after normalization')
    name = a.name or ('wasi-%s-%s' % (label, time.strftime('%Y%m%d-%H%M%S')))
    outdir = os.path.join(ROOT, 'results', name)
    os.makedirs(os.path.join(outdir, 'done'), exist_ok=True)
    os.makedirs(GEN, exist_ok=True)
    full = subprocess.run(['git', '-C', TOP, 'rev-parse', 'HEAD'], capture_output=True, text=True).stdout.strip()
    commit = full[:7]
    run_identity = {
        'commit': full, 'runner': runner_name(a.indexed),
        'run_timeout': RUN_TIMEOUT, 'lean_timeout': a.timeout, 'lift': not a.no_lift,
        'modules': [m['id'] for m in mods],
        'runtime_sha256': {name: hashlib.sha256(Path(path).read_bytes()).hexdigest()
                           for name, path in [('model', MODEL), ('node', shutil.which('node') or 'node'),
                                              ('wasmtime', WASMTIME), ('runner', NODE_RUNNER)]},
    }
    identity_path = os.path.join(outdir, 'configuration.json')
    if a.resume and os.path.exists(identity_path) and json.load(open(identity_path)) != run_identity:
        ap.error('resume would mix different revisions, scopes, runners, or budgets; use a new --name')
    if a.resume and not os.path.exists(identity_path) and os.listdir(os.path.join(outdir, 'done')):
        ap.error('resume requires an existing configuration tied to the original runner')
    if not a.resume and os.listdir(os.path.join(outdir, 'done')):
        ap.error('existing WASI checkpoints found; use --resume or choose a new --name')
    if not os.path.exists(identity_path) or not a.resume:
        with open(identity_path, 'w') as f:
            json.dump(run_identity, f, indent=1)

    if label == 'heldout':
        dirty = subprocess.run(['git', '-C', TOP, 'status', '--porcelain', '--untracked-files=no'], capture_output=True, text=True).stdout.strip()
        full = subprocess.run(['git', '-C', TOP, 'rev-parse', 'HEAD'], capture_output=True, text=True).stdout.strip()
        with open(os.path.join(ROOT, 'results', 'HELDOUT_TOUCHES.log'), 'a') as f:
            f.write('%s run=%s commit=%s dirty=%s filter=%s modules=%d track=%s%s%s\n' % (
                time.strftime('%Y-%m-%d %H:%M:%S'), name, full, 'yes' if dirty else 'no', a.filter, len(mods), a.track,
                ' lift=no' if a.no_lift else '', ' resume=yes' if a.resume else ''))
    t0 = time.time()
    results = []

    def one(m):
        keep = Path(outdir) / 'done' / (evidence_key(m) + '.json')
        if a.resume and keep.exists():
            old = json.loads(keep.read_bytes())
            validate_cached(old, m, run_identity)
            return old
        r = eval_module(m, outdir, a.timeout, a.lean_jobs, not a.no_lift, indexed=a.indexed)
        temp = keep.with_suffix('.tmp')
        temp.write_text(json.dumps(r))
        temp.replace(keep)
        return r
    with ThreadPoolExecutor(max_workers=a.j) as ex:
        for i, r in enumerate(ex.map(one, mods)):
            results.append(r)
            ok = not r['errors'] and all(item_passes(it, not a.no_lift) for it in r['items'].values())
            print('[%d/%d] %s %s  %s' % (i + 1, len(mods), 'ok  ' if ok else 'FAIL', r['id'],
                                         '' if ok else '; '.join(r['errors'] + [it.get('why', '') for it in r['items'].values() if it.get('why')])[:300]),
                  flush=True)
    json.dump({'commit': commit, 'run_identity': run_identity, 'results': results},
              open(os.path.join(outdir, 'results.json'), 'w'), indent=1)
    s = summarize(results, '%s %s, run %s, commit %s' % (a.track if not a.dir else a.dir, label, name, commit), lifted=not a.no_lift)
    if RUN_TIMEOUT != 120:
        s += '\nrun limit: %d s per run (the default is 120 s)' % RUN_TIMEOUT
    s += '\nmodel runner: ' + run_identity['runner']
    s += '\nwall time: %.0fs' % (time.time() - t0)
    open(os.path.join(outdir, 'summary.txt'), 'w').write(s + '\n')
    print(s)


if __name__ == '__main__':
    main()
