#!/usr/bin/env python3
"""Re-check lifted modules with an independent type checker.

  python3 bench/nanoda.py NAMESPACE [NAMESPACE ...] [--name RUN] [--threads N] [--stack-mib N]

NAMESPACE is a module already checked by Lean (`wasm2lean check`, `bench/run.py`): its root
file lean/Generated/NAMESPACE.olean must exist (or use --build-dir and --library-dir).  For each, `leanexport` (lean4export) writes
the whole environment of the root file (Lean's own library, the Wasm2Lean definitions and
every declaration of the module) and `nanoda_bin`, a type checker for Lean 4 written
independently of Lean's kernel, checks every declaration of it again.  Only `propext`,
`Classical.choice` and `Quot.sound` are permitted: a declaration that uses any other axiom
is an error.  Results: bench/results/RUN/nanoda.json.

  python3 bench/nanoda.py MODULE --namespace-count NAME=COUNT [--namespace-count ...]

For large certificates, replay every safe declaration in the listed top-level namespaces
and their transitive dependencies. Each COUNT must match the kernel's theorem count
for that namespace. This avoids independently rechecking unrelated tooling.

  python3 bench/nanoda.py --controls BASE [--name RUN]

writes two negative controls on top of the checked module BASE and expects nanoda to refuse
both: a false statement about BASE admitted with `sorry`, and a true one proved with
`native_decide` (its native-evaluation axiom is not permitted).

Both tools must be on PATH or in the directory of `lean` ($LEAN_BIN).
"""
import argparse, json, os, re, shutil, subprocess, sys, tempfile, time

ROOT = os.path.dirname(os.path.abspath(__file__))
TOP = os.path.dirname(ROOT)
GEN = os.path.join(TOP, 'lean', 'Generated')
LIB = os.path.join(TOP, 'lean', '.lake', 'build', 'lib', 'lean')
AXIOMS = ['propext', 'Classical.choice', 'Quot.sound']
DEFAULT_STACK_MIB = 1024


def tool(name):
    b = os.environ.get('LEAN_BIN')
    if b and os.path.exists(os.path.join(b, name)):
        return os.path.join(b, name)
    p = shutil.which(name)
    if p:
        return p
    lean = shutil.which('lean')
    if lean and os.path.exists(os.path.join(os.path.dirname(os.path.realpath(lean)), name)):
        return os.path.join(os.path.dirname(os.path.realpath(lean)), name)
    sys.exit('%s not found' % name)


def namespace_counts(specs):
    counts = {}
    for spec in specs:
        ns, _, count = spec.partition('=')
        if not ns.isidentifier() or ns in counts or not re.fullmatch('[1-9][0-9]*', count):
            raise ValueError('expected a unique top-level namespace and positive theorem count: ' + spec)
        counts[ns] = int(count)
    return counts


def export_module(ns, exp, counts=None, *, build_dir=None, library_dir=None):
    """Export the actual audited environment, with no success verdict yet."""
    build_dir = GEN if build_dir is None else str(build_dir)
    library_dir = LIB if library_dir is None else str(library_dir)
    env = dict(os.environ, LEAN_PATH=library_dir + os.pathsep + build_dir)
    if os.environ.get('LEAN_BIN'):
        env['PATH'] = os.environ['LEAN_BIN'] + os.pathsep + env.get('PATH', '')
    if counts:
        cmd = [tool('lean'), '--run', os.path.join(ROOT, 'ExportNamespaces.lean'), ns]
        cmd.extend(f'{name}={n}' for name, n in counts.items())
    else:
        cmd = [tool('leanexport'), ns]
    t0 = time.time()
    with open(exp, 'wb') as f:
        p = subprocess.run(cmd, cwd=build_dir, env=env, stdout=f, stderr=subprocess.PIPE)
    t_export = time.time() - t0
    size = os.path.getsize(exp)
    row = dict(module=ns, export_bytes=size, t_export=round(t_export, 1))
    if counts:
        row['namespace_theorems'] = counts
    if p.returncode != 0:
        row.update(ok=False, error='leanexport: ' + p.stderr.decode(errors='replace')[:300])
    return row


def resources(pid):
    """Operational diagnostics only, never evidence of checked theorems."""
    try:
        with open(f'/proc/{pid}/status') as f:
            return {k: v.strip() for k, _, v in (line.partition(':') for line in f)}
    except OSError:
        return {}


def run_checker(config, progress_seconds=None, *, rss_limit_mib=None, timeout=None, usage=None):
    """Wait for the actual exit code. A checker stopped at a limit is a failure, never a verdict."""
    cmd = [tool('nanoda_bin'), config]
    usage = {} if usage is None else usage
    limited = rss_limit_mib is not None or timeout is not None
    if progress_seconds is None and not limited:
        return subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if progress_seconds is not None and progress_seconds <= 0:
        raise ValueError('progress interval must be positive')
    started = time.monotonic()
    report = started + (progress_seconds or float('inf'))
    with subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT) as child:
        while True:
            try:
                out, _ = child.communicate(timeout=0.5 if limited else progress_seconds)
                return subprocess.CompletedProcess(cmd, child.returncode, stdout=out)
            except subprocess.TimeoutExpired:
                now, seen = time.monotonic(), resources(child.pid)
                mib = sum(int(seen.get(k, '0').split()[0]) for k in ('VmRSS', 'VmSwap')) // 1024
                usage['peak_mib'] = max(usage.get('peak_mib', 0), mib)
                if rss_limit_mib is not None and mib > rss_limit_mib:
                    usage['stopped'] = 'memory'
                elif timeout is not None and now - started > timeout:
                    usage['stopped'] = 'time'
                if 'stopped' in usage:
                    child.kill()
                    out, _ = child.communicate()
                    return subprocess.CompletedProcess(cmd, child.returncode, stdout=out)
                if limited and now < report:
                    continue
                report = now + (progress_seconds or 0)
                resource = ', '.join(f'{k}: {seen[k]}' for k in ('VmRSS', 'VmHWM', 'VmSwap', 'Threads')
                                     if k in seen) or 'resource telemetry unavailable'
                try:
                    with open('/proc/meminfo') as f:
                        host = ', '.join(line.strip() for line in f
                                         if line.startswith(('MemAvailable:', 'SwapTotal:', 'SwapFree:')))
                except OSError:
                    host = 'host telemetry unavailable'
                print(f'Nanoda still running after {now - started:.0f}s'
                      f' ({resource}; host: {host})', flush=True)


def check_export(exp, row, threads, tmp, *, stack_mib=DEFAULT_STACK_MIB,
                 progress_seconds=None, assumed=(), rss_limit_mib=None, timeout=None):
    """Check an exact export using the same strict independent policy.

    `assumed` names the theorems a shard states without proof (see bench/nanoda_shards.py);
    it is empty for a whole export."""
    row = dict(row, stack_size_bytes=stack_mib * (1 << 20), threads=threads)
    sharded = row.get('sharded', False)
    if assumed and not sharded:
        raise ValueError('only a shard may assume theorems')
    if 'error' in row:
        return row
    if not row['export_bytes'] or os.path.getsize(exp) != row['export_bytes']:
        raise ValueError('missing or changed export size')
    counts = row.get('namespace_theorems')
    cfg = os.path.join(tmp, row['module'] + '.json')
    config = {'export_file_path': str(exp), 'use_stdin': False, 'num_threads': threads,
               'stack_size_bytes': row['stack_size_bytes'], 'permitted_axioms': [*AXIOMS, *assumed],
               'unpermitted_axiom_hard_error': bool(counts) or sharded, 'nat_extension': True, 'string_extension': True,
               'print_success_message': True}
    with open(cfg, 'w') as f:
        json.dump(config, f)
    t0, usage = time.time(), {}
    q = run_checker(cfg, progress_seconds, rss_limit_mib=rss_limit_mib, timeout=timeout, usage=usage)
    out = q.stdout.decode(errors='replace')
    m = re.search(r'Checked (\d+) declarations with no typechecker errors', out)
    row.update(t_check=round(time.time() - t0, 1), rc=q.returncode, ok=bool(m) and q.returncode == 0,
               declarations=int(m.group(1)) if m else None, output=out[-600:], **usage)
    if 'stopped' in usage:
        row['ok'] = False
    if counts and row['ok'] and row['declarations'] < sum(counts.values()):
        row.update(ok=False, error='Nanoda did not report enough checked declarations')
    return row


def check(ns, threads, tmp, counts=None, *, stack_mib=DEFAULT_STACK_MIB):
    exp = os.path.join(tmp, ns + '.export')
    row = export_module(ns, exp, counts)
    try:
        return check_export(exp, row, threads, tmp, stack_mib=stack_mib)
    finally:
        os.remove(exp)


CONTROLS = {
    'NanodaCtlSorry': 'theorem NanodaCtlSorry.false_claim : %s.module.funcs.length = 100000 := sorry\n',
    'NanodaCtlNative': 'theorem NanodaCtlNative.claim : (%s.module.funcs.length == 100000) = false := by native_decide\n',
}


def write_controls(base):
    env = dict(os.environ, LEAN_PATH=LIB + ':' + GEN)
    for name, thm in CONTROLS.items():
        src = os.path.join(GEN, name + '.lean')
        open(src, 'w').write('import %s\nopen Wasm2Lean\n%s' % (base, thm % base))
        target = os.path.join(GEN, name + '.olean')
        if os.path.exists(target):
            os.remove(target)
        subprocess.run([tool('lean'), '-o', name + '.olean', name + '.lean'], cwd=GEN, env=env, check=True)
    return list(CONTROLS)


def refused_as_expected(row):
    """An export error, a signal or an unrelated type error is not a negative control."""
    ns = row['module']
    marker = {'NanodaCtlSorry': 'false_claim depends on sorryAx',
              'NanodaCtlNative': 'claim depends on NanodaCtlNative.claim._native.native_decide.'}[ns]
    return (not row['ok'] and row.get('rc', 0) > 0 and
            ('declaration ' + ns + '.' + marker) in row.get('output', ''))


def main():
    global GEN, LIB
    ap = argparse.ArgumentParser()
    ap.add_argument('modules', nargs='+')
    ap.add_argument('--namespace-count', action='append', default=[], metavar='NAME=COUNT',
                    help='export each audited namespace plus dependencies (single module only)')
    ap.add_argument('--controls', action='store_true', help='MODULES is one checked module; check the two controls on it')
    ap.add_argument('--name', default='nanoda-' + time.strftime('%Y%m%d-%H%M%S'))
    ap.add_argument('--threads', type=int, default=1)
    ap.add_argument('--stack-mib', type=int, default=DEFAULT_STACK_MIB,
                    help='stack size per Nanoda checking worker in MiB (default: %(default)s)')
    ap.add_argument('--build-dir', default=GEN, help='directory of the certificate .olean files')
    ap.add_argument('--library-dir', default=LIB, help='Lean project library directory containing Wasm2Lean.olean')
    a = ap.parse_args()
    if a.stack_mib <= 0:
        ap.error('--stack-mib must be positive')
    GEN, LIB = os.path.abspath(a.build_dir), os.path.abspath(a.library_dir)
    if not os.path.isdir(GEN) or not os.path.isdir(LIB):
        ap.error('the requested certificate and Lean library directories must exist')
    if a.namespace_count and (a.controls or len(a.modules) != 1):
        ap.error('--namespace-count requires one module and no --controls')
    try:
        counts = namespace_counts(a.namespace_count)
    except ValueError as e:
        ap.error(str(e))
    if a.controls and len(a.modules) != 1:
        ap.error('--controls takes one base module')
    for ns in a.modules:
        if not all(part.isidentifier() for part in ns.split('.')):
            ap.error('not a valid dotted module name: %s' % ns)
        if not os.path.isfile(os.path.join(GEN, ns.replace('.', os.sep) + '.olean')):
            ap.error('missing compiled module %s. Run wasm2lean check first.' % ns)
    out = os.path.join(ROOT, 'results', a.name)
    os.makedirs(out, exist_ok=True)
    rows = []
    mods = write_controls(a.modules[0]) if a.controls else a.modules
    with tempfile.TemporaryDirectory() as tmp:
        for ns in mods:
            r = check(ns, a.threads, tmp, counts, stack_mib=a.stack_mib)
            if a.controls:
                r['expected_refusal'] = refused_as_expected(r)
            rows.append(r)
            print('%-44s %s  %s declarations  export %.0f MB in %.0f s, checked in %s s' % (
                ns, 'ACCEPTED' if r['ok'] else 'NOT ACCEPTED', format(r.get('declarations') or 0, ','),
                r['export_bytes'] / 1e6, r['t_export'], r.get('t_check')), flush=True)
            if not r['ok']:
                print(r.get('error') or r.get('output'), file=sys.stderr)
            with open(os.path.join(out, 'nanoda.json'), 'w') as f:
                json.dump(rows, f, indent=1)
    bad = [r['module'] for r in rows if not r['ok']]
    if a.controls:
        unexpected = [r['module'] for r in rows if not r['expected_refusal']]
        good = not unexpected
        print('negative controls: %s' % ('both refused, as expected' if good else 'NOT AS EXPECTED: %s'
                                          % ', '.join(unexpected)))
        sys.exit(0 if good else 1)
    print('%d of %d modules accepted by nanoda (permitted axioms: %s)' % (len(rows) - len(bad), len(rows), ', '.join(AXIOMS)))
    sys.exit(1 if bad else 0)


if __name__ == '__main__':
    main()
