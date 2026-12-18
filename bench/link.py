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
    cmd = [MODEL, '--stdin', os.path.join(w, 'stdin'), '--dir', d, '--out-dir', o, '--argv0', W.ARGV0] + (['--strict'] if strict else [])
    for k, v in (case.get('env') or {}).items():
        cmd += ['--env', '%s=%s' % (k, v)]
    cmd += ['%s=%s' % m for m in mods] + ['--wasi', '--'] + list(case.get('args') or [])
    p = W.run_limited(cmd, timeout)
    if p is None:
        return {'status': 'timeout', 'code': None, 'stdout': '', 'stderr': '', 'files': {}}
    err, status, code = p.stderr, 'exit', p.returncode
    if p.returncode == 134 and err.endswith(b'w2llink: wasm trap\n'):
        status, err = 'trap', err[:-len(b'w2llink: wasm trap\n')]
    elif p.returncode == 2 or p.returncode < 0:
        status = 'crash rc=%d' % p.returncode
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
    tot = ok = refs = 0
    for e in es:
        items = run_entry(e, os.path.join(work, re.sub(r'\W', '_', e['id'])), model=not a.refs_only)
        for n, it in items.items():
            tot += 1
            refs += it['refs_agree']
            ok += bool(it.get('diff'))
            if not it['refs_agree'] or (not a.refs_only and not it['diff']):
                print('DIFF %s %s: %s' % (e['id'], n, it.get('why')))
    print('%s: %d items, references agree on %d%s' % (a.split, tot, refs, '' if a.refs_only else ', model agrees with both on %d' % ok))
    return 0 if (refs == tot and (a.refs_only or ok == tot)) else 1


def main():
    ap = argparse.ArgumentParser()
    sub = ap.add_subparsers(dest='cmd', required=True)
    r = sub.add_parser('run')
    r.add_argument('--split', default='dev', choices=['dev', 'heldout', 'all'])
    r.add_argument('--filter')
    r.add_argument('--refs-only', action='store_true', help='Node against wasmtime only (used before the split was frozen)')
    r.add_argument('--manifest')
    a = ap.parse_args()
    if a.cmd == 'run':
        if a.manifest:
            global load
            man = json.load(open(a.manifest))
            load = lambda split, filt: [e for e in man['modules'] if not filt or re.search(filt, e['id'])]
        sys.exit(cmd_run(a))


if __name__ == '__main__':
    main()
