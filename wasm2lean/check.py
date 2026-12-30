"""Check lifted modules with Lean.

A small module is one Lean file.  A large one is written as several files
(`ModuleLifter.lift_files`): the file literal, batches of code with their decode
facts, the module with its decode certificate, batches of lifted functions, and a
root file that imports everything and runs the axiom audit.  The files of one
level depend only on earlier levels, so each level is checked in parallel; every
file is compiled to an `.olean` that later levels import.

Nothing here is trusted: this module only runs `lean` and reads what it prints.
"""
import os, re, subprocess, sys, threading, time, resource
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from . import lift as _lift
from .runtime import project_dir

HERE = os.path.dirname(os.path.abspath(__file__))
LEAN_DIR = str(project_dir())
LIB = os.path.join(LEAN_DIR, '.lake', 'build', 'lib', 'lean')
STD_AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}
DECL_RE = re.compile(r'(?:theorem|defnode|def)\s+([\w.]+)')
AUDIT_RE = re.compile(r'w2l_audit theorems=(\d+) axioms=\[(.*?)\] decode_axioms=\[(.*?)\]', re.S)


def lean_exe():
    b = os.environ.get('LEAN_BIN')
    return os.path.join(b, 'lean') if b else 'lean'


def _unlimited_stack():
    try:
        resource.setrlimit(resource.RLIMIT_STACK, (resource.RLIM_INFINITY, resource.RLIM_INFINITY))
    except Exception:
        pass


def run_lean(args, cwd, lean_path, timeout=None, env=None):
    """run `lean args` with the variables `env` added; returns dict(rc, out, wall, cpu, rss_mb, timed_out)"""
    env = dict(os.environ, LEAN_PATH=lean_path, **(env or {}))
    # With an external --dir, elan cannot find lean/lean-toolchain from cwd.
    # Respect explicit toolchain overrides, even outside the project.
    if not env.get('LEAN_BIN') and not env.get('ELAN_TOOLCHAIN'):
        toolchain = os.path.join(LEAN_DIR, 'lean-toolchain')
        if not os.path.isfile(toolchain):
            sys.exit('wasm2lean: Lean project unavailable; run `wasm2lean setup` or set WASM2LEAN_LEAN_DIR')
        with open(toolchain) as pin:
            env['ELAN_TOOLCHAIN'] = pin.read().strip()
    t0 = time.time()
    p = subprocess.Popen([lean_exe()] + list(args), cwd=cwd, env=env, stdout=subprocess.PIPE,
                         stderr=subprocess.STDOUT, preexec_fn=_unlimited_stack)
    killed = [False]

    def kill():
        killed[0] = True
        try:
            p.kill()
        except Exception:
            pass
    timer = threading.Timer(timeout, kill) if timeout else None
    if timer:
        timer.start()
    with p.stdout as pipe:
        out = pipe.read().decode('utf8', 'replace')
    _, status, ru = os.wait4(p.pid, 0)
    if timer:
        timer.cancel()
    p.returncode = os.waitstatus_to_exitcode(status) if hasattr(os, 'waitstatus_to_exitcode') else status
    return dict(rc=p.returncode, out=out, wall=time.time() - t0, cpu=ru.ru_utime + ru.ru_stime,
                rss_mb=ru.ru_maxrss / 1024.0, timed_out=killed[0])


def decl_errors(text, out):
    """names of the declarations of `text` that Lean reported an error in (None: an error
    outside any declaration)"""
    decl_at = []
    for i, line in enumerate(text.split('\n'), 1):
        mm = DECL_RE.match(line)
        if mm:
            decl_at.append((i, mm.group(1)))
    bad = []
    # #print axioms emits declaration names verbatim, including e.g. s_error.
    # Recognize diagnostic headers, including Lean's named error codes.
    for mm in re.finditer(r'^(?:[^\n]*?:(\d+):\d+:[ \t]*)?(?:fatal )?error'
                          r'(?:\([^\n)]*\))?(?:[ \t]*:|[ \t]*$)', out, re.M):
        ln = int(mm.group(1) or 0)
        name = None
        for i, nm in decl_at:
            if i <= ln:
                name = nm
            else:
                break
        bad.append(name)
    return bad


def generated_dependencies(files, levels):
    """Read actual generated imports and fail if the stated dependency order is wrong.

    Generated modules have one import per line, before the options and namespace.
    Ignore the external library import, not any dependency in the generated graph.
    """
    layers = {p: i for i, level in enumerate(levels) for p in level}
    if len(layers) != sum(len(level) for level in levels) or set(layers) != set(files):
        raise ValueError('generated schedule does not cover each file exactly once')
    by_module = {p[:-5].replace('/', '.'): p for p in files}
    result = {}
    for path, source in files.items():
        imports = re.findall(r'^import ([A-Za-z0-9_.]+)\s*$', source.split('set_option', 1)[0], re.M)
        deps = {by_module[name] for name in imports if name in by_module}
        if any(layers[dep] >= layers[path] for dep in deps):
            raise ValueError('generated import is not in an earlier layer: ' + path)
        result[path] = deps
    return result


def schedule_ready(dependencies, run, good, jobs, *, keep_going, weight, alive):
    """Run a file only after every generated import succeeded in this run.

    Prioritize larger ready inputs; this is a heuristic, not a proof assumption.
    Failure stops new work by default. Explicit recovery can continue independent
    work, but never falls back to a pre-existing object for a failed import.
    """
    pending, completed, accepted, active = set(dependencies), {}, set(), {}
    stop = False
    with ThreadPoolExecutor(max_workers=max(1, jobs)) as pool:
        while active or pending:
            ready = (() if stop or not alive() else
                     sorted((p for p in pending if dependencies[p] <= accepted),
                            key=lambda p: (-weight[p], p)))
            for path in ready[:max(0, jobs - len(active))]:
                pending.remove(path)
                active[pool.submit(run, path)] = path
            if not active:
                break
            done, _ = wait(active, return_when=FIRST_COMPLETED)
            for future in done:
                path = active.pop(future)
                result = future.result()
                completed[path] = result
                if good(result):
                    accepted.add(path)
                elif not keep_going:
                    stop = True
    return completed, pending

def check(ml, outdir, jobs=1, timeout=900, split=None, only=None, keep_going=False, mutate=None,
          olean=False, ready_schedule=False, before_write=None):
    """Lift module `ml` (a ModuleLifter) into `outdir` and check it with Lean.

    split: True / False, or None to decide by size.  mutate: a function applied to
    the dict of lifted files before they are written.  before_write: validate the
    actual generated files before creating any paths or starting Lean. Returns a dict:
      files      [(path, bytes)] written, in checking order
      out        everything Lean printed
      bad        names of declarations with errors (None for an error elsewhere)
      audit      dict(theorems, axioms, decode_axioms) or None
      ok         no error, no timeout, both axiom audits clean
      wall, cpu, rss_mb (largest process), timed_out, lean_bytes
      per_file   [dict(path, rc, wall, cpu, rss_mb)]
    """
    if split is None:
        split = len(ml.data) > _lift.SPLIT_THRESHOLD
    t0 = time.time()
    if split:
        files, levels = ml.lift_files(only=only)
    else:
        files = {ml.name + '.lean': ml.lift(only=only)}
        levels = [[ml.name + '.lean']]
    t_lift = time.time() - t0
    if mutate is not None:
        mutate(files)        # negative controls tamper with the lifted text here
    if before_write is not None:
        before_write(files)
    for path, text in files.items():
        full = os.path.join(outdir, path)
        os.makedirs(os.path.dirname(full), exist_ok=True)
        with open(full, 'w', encoding='utf-8', newline='\n') as f:
            f.write(text)
    lean_path = LIB + os.pathsep + outdir
    res = dict(files=[(p, len(files[p])) for lv in levels for p in lv], out='', bad=[], audit=None, ok=False,
               wall=0.0, cpu=0.0, rss_mb=0.0, timed_out=False, unstarted=[], lean_bytes=sum(len(t) for t in files.values()),
               per_file=[], t_lift=t_lift, split=bool(split))
    deadline = time.time() + timeout if timeout else None
    t0 = time.time()
    failed = False

    def one(path):
        left = max(1.0, deadline - time.time()) if deadline else None
        if split or olean:      # `olean`: the module will be imported (by a link certificate)
            args = ['-o', path[:-5] + '.olean', path]
            # Lean writes no .olean for a file with errors: never leave one of an earlier run
            if os.path.exists(os.path.join(outdir, path[:-5] + '.olean')):
                os.remove(os.path.join(outdir, path[:-5] + '.olean'))
        else:
            args = [path]
        r = run_lean(args, outdir, lean_path, left)
        r['path'] = path
        return r
    def record(r):
        res['out'] += r['out']
        res['cpu'] += r['cpu']
        res['rss_mb'] = max(res['rss_mb'], r['rss_mb'])
        res['per_file'].append({k: r[k] for k in ('path', 'rc', 'wall', 'cpu', 'rss_mb', 'timed_out')})
        res['timed_out'] |= r['timed_out']
        bad = decl_errors(files[r['path']], r['out'])
        if r['rc'] != 0 and not bad:
            bad = [None]
        res['bad'].extend(bad)
        return not bad and not r['timed_out']

    if ready_schedule and split:
        deps = generated_dependencies(files, levels)

        def ready_good(r):
            return r['rc'] == 0 and not r['timed_out'] and not decl_errors(files[r['path']], r['out'])

        results, pending = schedule_ready(deps, one, ready_good, max(1, jobs),
                                          keep_going=keep_going,
                                          weight={p: len(source) for p, source in files.items()},
                                          alive=lambda: deadline is None or time.time() < deadline)
        for path in (p for level in levels for p in level):
            if path in results:
                failed = not record(results[path]) or failed
        res['unstarted'] = sorted(pending)
        res['timed_out'] |= bool(pending and deadline is not None and time.time() >= deadline)
        failed |= bool(pending)
    else:
        for level in levels:
            if failed and not keep_going:
                break
            with ThreadPoolExecutor(max_workers=max(1, jobs)) as ex:
                rs = list(ex.map(one, level))
            for r in rs:
                failed = not record(r) or failed
        ran = {r['path'] for r in res['per_file']}
        res['unstarted'] = sorted(set(files) - ran)
    res['wall'] = time.time() - t0
    am = AUDIT_RE.search(res['out'])
    if am:
        res['audit'] = dict(theorems=int(am.group(1)),
                            axioms=sorted(a.strip() for a in am.group(2).split(',') if a.strip()),
                            decode_axioms=sorted(a.strip() for a in am.group(3).split(',') if a.strip()))
    res['ok'] = not failed and not res['timed_out'] and audit_clean(res['audit'])
    return res


FUNC_EQ_RE = re.compile(r'f(\d+)\.(?:n\d+(?:\..*)?|K\d+|KA\d+|eq_zero|eq_succ)$')


def classify(bad):
    """(functions whose equations were rejected, decode certificate intact, other error).
    An error in a node function, a segment lemma or an equation concerns one function;
    an error in code, in a decode fact or in the module concerns the whole certificate."""
    bad_funcs, decode_ok, other = set(), True, False
    for name in bad:
        m = FUNC_EQ_RE.match(name or '')
        if m:
            bad_funcs.add(int(m.group(1)))
        elif name is None:
            other = True
        else:
            decode_ok = False
    return bad_funcs, decode_ok, other


def audit_clean(audit):
    """the equations and the decode certificate use Lean's three standard axioms only"""
    return (audit is not None and set(audit['axioms']) <= STD_AXIOMS
            and set(audit['decode_axioms']) <= STD_AXIOMS)
