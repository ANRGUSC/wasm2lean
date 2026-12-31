"""`wasm2lean prove contract`: prove a contract about an exported function without help.

The contract is a Lean file in the format of the CC2Lean kit (`pre` and `post` as Boolean
functions on scalars and byte regions) with a `contract.json` that lists the parameters.  This
module writes the Lean text: the decoded module with its decode certificate, and the command
`prove_contract`, which does the search and the proof inside Lean (`Wasm2Lean.Contract.Auto`).
Nothing here is trusted, and neither is what the contract file defines: `lean/CheckContract.lean`
reads the compiled theorem in a process of its own, compares its exact type with the file and the
contract, collects its axioms, and gives the label."""
import contextlib, hashlib, json, os, re, shutil, subprocess, sys, time
from . import lift as _lift
from .check import run_lean, lean_exe, LIB, LEAN_DIR, STD_AXIOMS

# the labels of a proof that the separate check accepted; only the first says that the contract holds at every call
PROVED = ('unconditional', 'start-data', 'conditional')
WIDTH = {'u8': 8, 'u16': 16, 'u32': 32, 'u64': 64, 'i8': 8, 'i16': 16, 'i32': 32, 'i64': 64}


def module_text(data, name):
    """the decoded module and the theorem that these are the bytes of the file"""
    ml = _lift.ModuleLifter(data, name)
    ml.build([])
    p = ml.parts
    out = list(p['banner']) + ml.OPTIONS + ['namespace %s\n' % name] + list(p['blob']) + [ml.NONCOMP]
    for k in range(len(ml.batches)):
        out.extend(ml.batch_code(k))
    out.extend(p['module'])
    out += ['end', 'end %s' % name]
    return ml, '\n'.join(out) + '\n'


def leb(b, i):
    r = s = 0
    while True:
        x = b[i]
        i += 1
        r |= (x & 127) << s
        s += 7
        if x < 128:
            return r, i


def exports(data):
    """name -> (kind, index), the constants of the globals, and whether there is a start function"""
    i, ex, gl, start = 8, {}, [], False
    while i < len(data):
        sid = data[i]
        n, i = leb(data, i + 1)
        e = i + n
        start |= sid == 8
        if sid == 7:
            c, j = leb(data, i)
            for _ in range(c):
                k, j = leb(data, j)
                nm = data[j:j + k].decode()
                j += k
                kind = data[j]
                idx, j = leb(data, j + 1)
                ex[nm] = (kind, idx)
        if sid == 6:
            c, j = leb(data, i)
            for _ in range(c):
                j += 2
                op = data[j]
                v, j = leb(data, j + 1) if op == 0x41 else (None, data.index(0x0b, j))
                gl.append(v)
                j += 1
        i = e
    return ex, gl, start


class Clock:
    """One time limit for everything that is done for one function.  Every stage gets what the stages before it left, never more; a stage
    that starts with nothing left does not run and counts as timed out.  `seconds` are wall-clock seconds by stage: `prove` and `refute` (Lean
    writes the proof), `check` (the separate check of either, inside the limit too), `search`, and `prepare` for all the rest (the contract
    is compiled, the module is decoded)."""

    def __init__(self, limit=300):
        self.limit, self.t0, self.seconds, self.mb = limit, time.monotonic(), {}, 0

    def left(self):
        return self.limit - (time.monotonic() - self.t0)

    @contextlib.contextmanager
    def stage(self, name):
        t = time.monotonic()
        try:
            yield
        finally:
            self.seconds[name] = self.seconds.get(name, 0) + time.monotonic() - t

    def lean(self, args, cwd, path, most=None, env=None):
        """`run_lean` with what is left, or `most` if that is less"""
        t = self.left() if most is None else min(most, self.left())
        if t <= 0:
            return dict(rc=1, out='', wall=0.0, cpu=0.0, rss_mb=None, timed_out=True)
        r = run_lean(args, cwd, path, t, env)
        self.mb = max(self.mb, r.get('rss_mb') or 0)
        return r

    def prover(self):
        """the environment of the process that writes a proof: it stops 20 seconds before the end by itself, to say what is open.
        The kernel checks everything in `judge`; with W2L_LATER that process leaves out the check of the cases, and nothing it says counts."""
        t = int(max(1, self.left() - 20))
        return {'W2L_LATER': '1', 'W2L_TMAX': str(min(t, int(os.environ.get('W2L_TMAX') or t)))}

    def fields(self):
        """seconds by stage, their sum, and the peak of all Lean processes, for a row"""
        s = {k: round(v, 1) for k, v in self.seconds.items()}
        s['prepare'] = max(0.0, round(self.limit - self.left() - sum(s.values()), 1))
        return {'stages': s, 'together': round(sum(s.values()), 1), 'peak_mb': self.mb or None, 'check_clock': 'inside the limit'}


def prove(wasm, cdir, kit_lean, out, timeout=300, verbose=False, options='', clock=None):
    """Returns the result row of one contract.  `seconds` is the proof attempt and its separate check.  With `clock` the attempt has what is
    left on it instead of `timeout`."""
    clock = clock or Clock(timeout)
    data = open(wasm, 'rb').read()
    c = json.load(open(os.path.join(cdir, 'contract.json')))
    i = c['id']
    row = {'id': i, 'sha256': hashlib.sha256(data).hexdigest(), 'label': 'inconclusive', 'cause': ''}
    # nothing of an earlier run may stay: neither a compiled proof nor a log
    os.makedirs(out, exist_ok=True)
    for o in ('CC2Lean.olean', 'Contract.olean', 'Proof.olean', 'Proof.lean', 'lean.log', 'check.log'):
        if os.path.exists(os.path.join(out, o)):
            os.remove(os.path.join(out, o))
    try:
        ex, gl, start = exports(data)
    except (IndexError, ValueError) as e:
        return dict(row, label='unsupported', cause='import: %r' % e)
    fn = 'cc2lean_' + i
    if ex.get(fn, (None,))[0] != 0:
        return dict(row, label='unsupported', cause='error: the module does not export the function cc2lean_<id>')
    if start:
        return dict(row, label='unsupported', cause='the module has a start function, which runs before the first call; the theorem would not cover what it changes')
    if ex.get('__heap_base', (None,))[0] != 3 or ex['__heap_base'][1] >= len(gl) or gl[ex['__heap_base'][1]] is None:
        return dict(row, label='unsupported', cause='error: the module does not export the constant __heap_base')
    hb = gl[ex['__heap_base'][1]]
    pk = '[' + ', '.join('.reg' if p['kind'] == 'region' else '.sc %d %s' % (WIDTH[p['kind']], 'true' if p['kind'][0] == 'i' else 'false')
                         for p in c['params']) + ']'
    ret = 'none' if c['returns'] == 'void' else '(some %d)' % WIDTH[c['returns']]
    path = LIB + ':' + out
    for src, o in ((kit_lean, 'CC2Lean'), (os.path.join(cdir, 'Contract.lean'), 'Contract')):
        r = clock.lean(['-R', os.path.dirname(src), '-o', os.path.join(out, o + '.olean'), src], out, path, 120)
        if r['timed_out']:
            return dict(row, cause='time limit')
        if r['rc']:
            return dict(row, cause='the contract does not compile: ' + r['out'][-300:])
    try:
        ml, text = module_text(data, 'M_' + i)
    except Exception as e:
        return dict(row, label='unsupported', cause='import: %s' % e)
    f = ex[fn][1]
    body = re.sub(r'^import .*$', '', text, flags=re.M)
    src = f'''import Wasm2Lean
import Wasm2Lean.Contract.Auto
import Contract
{body}
open Wasm2Lean Wasm2Lean.Contract
prove_contract P_{i} M_{i} "{os.path.abspath(wasm)}" {f} {hb} {pk} {ret} {i}{' +verbose' if verbose else ''}{options}
-- `{i}.fulfilled`: the file with SHA-256 {row['sha256']} meets the contract {i}
meet_contract Meet_{i} P_{i} M_{i} {f} {hb} {pk} {ret} {i} "{fn}"
'''
    lf = os.path.join(out, 'Proof.lean')
    open(lf, 'w').write(src)
    with clock.stage('prove'):
        r = clock.lean(['-M', '5500', '-j', '2', '-o', os.path.join(out, 'Proof.olean'), lf], out, path, env=clock.prover())
    row['seconds'] = round(r['wall'], 1)
    row['cpu'] = round(r.get('cpu') or 0, 1)
    row['rss_mb'] = r.get('rss_mb')
    open(os.path.join(out, 'lean.log'), 'w').write(r['out'])
    row['all_lengths'] = 'proved for all lengths at once' in r['out']      # by induction over loops, not case by case
    errs = re.findall(r'error[^:]*: (.*?)(?=\n\S*Proof.lean|\Z)', r['out'], re.S)
    if r.get('timed_out'):
        return dict(row, cause='time limit')
    if r['rc']:
        return dict(row, cause=' '.join((errs[0] if errs else r['out'][-300:]).split())[:300])
    with clock.stage('check'):
        v, r = judge(wasm, cdir, out, clock=clock)
    open(os.path.join(out, 'check.log'), 'w').write(r['out'])
    row['seconds'] = round(row['seconds'] + r['wall'], 1)
    row['cpu'] = round(row['cpu'] + (r.get('cpu') or 0), 1)
    row['rss_mb'] = max(row['rss_mb'] or 0, r.get('rss_mb') or 0)
    if r.get('timed_out'):
        row['cause'] = 'time limit in the separate check'
    elif 'label' in v:
        row.update(v)
    else:
        row['cause'] = 'the separate check refused the proof: ' + v['refused'][:300]
    return row


def judge(wasm, cdir, out, timeout=300, refuted=False, clock=None):
    """What the compiled theorem in `out` claims, by CheckContract.lean, which loads nothing of the contract's syntax and has the
    kernel check it again.  Returns (label, premises, written ranges and axioms, or the reason of a refusal; the run).
    A `conditional` answer also has `not_start_data`, why the theorem is not in the class `start-data`.
    With `refuted` the theorem must be `<id>.refuted`, the negation, and the only label is `refuted`."""
    clock = clock or Clock(timeout)
    sysroot = subprocess.run([lean_exe(), '--print-prefix'], cwd=LEAN_DIR, capture_output=True, text=True).stdout.strip()
    r = clock.lean(['-M', '5500', '-j', '2', '-s', '1000000', '--run', os.path.join(LEAN_DIR, 'CheckContract.lean'), os.path.join(sysroot, 'lib', 'lean'), LIB, out,
                  os.path.abspath(wasm), os.path.join(cdir, 'contract.json')] + (['refuted'] if refuted else []), LEAN_DIR, LIB)
    lines = [l for l in r['out'].splitlines() if l.startswith('{')]
    v = json.loads(lines[-1]) if lines else {'refused': r['out'][-300:] or 'no answer'}
    if r['rc'] or v.get('label') not in (('refuted',) if refuted else PROVED) or not set(v.get('axioms', ['?'])) <= STD_AXIOMS:
        v = {'refused': v.get('refused', 'unexpected answer')}
    return v, r


def refute(wasm, cdir, kit_lean, out, inp, timeout=300, verbose=False, options='', clock=None):
    """A Lean proof that the function breaks its contract, from one input `(scalars, regions)`: scalars as numbers, regions as bytes.
    Writes `Proof.lean` with `refute_contract`, which runs the input in the kernel, and lets the separate check judge `<id>.refuted`.
    Returns `lean_refuted` (the check accepted the theorem), `refute_seconds`, `refute_rss_mb`, and `refute_cause` when it did not.
    With `clock` it has what is left on it instead of `timeout`."""
    clock = clock or Clock(timeout)
    data = open(wasm, 'rb').read()
    c = json.load(open(os.path.join(cdir, 'contract.json')))
    i = c['id']
    row = {'lean_refuted': False, 'refute_seconds': 0.0, 'refute_rss_mb': None, 'refute_cause': ''}
    os.makedirs(out, exist_ok=True)
    for o in ('CC2Lean.olean', 'Contract.olean', 'Proof.olean', 'Proof.lean', 'lean.log', 'check.log'):
        if os.path.exists(os.path.join(out, o)):
            os.remove(os.path.join(out, o))
    kinds = [p['kind'] for p in c['params']]
    scalars, regions = [int(x) for x in inp[0]], [bytes(x) for x in inp[1]]
    if len(scalars) != sum(k != 'region' for k in kinds) or len(regions) != kinds.count('region') or min(scalars, default=0) < 0:
        return dict(row, refute_cause='the input is not admitted: it does not have the parameters of the contract')
    try:
        ex, gl, start = exports(data)
        fn = 'cc2lean_' + i
        if ex.get(fn, (None,))[0] != 0 or start or ex.get('__heap_base', (None,))[0] != 3 or gl[ex['__heap_base'][1]] is None:
            return dict(row, refute_cause='unsupported: the module has a start function or does not export cc2lean_<id> and the constant __heap_base')
        hb = gl[ex['__heap_base'][1]]
        ml, text = module_text(data, 'M_' + i)
    except Exception as e:
        return dict(row, refute_cause='import: %r' % e)
    pk = '[' + ', '.join('.reg' if k == 'region' else '.sc %d %s' % (WIDTH[k], 'true' if k[0] == 'i' else 'false') for k in kinds) + ']'
    ret = 'none' if c['returns'] == 'void' else '(some %d)' % WIDTH[c['returns']]
    path = LIB + ':' + out
    for src, o in ((kit_lean, 'CC2Lean'), (os.path.join(cdir, 'Contract.lean'), 'Contract')):
        r = clock.lean(['-R', os.path.dirname(src), '-o', os.path.join(out, o + '.olean'), src], out, path, 120)
        if r['timed_out']:
            return dict(row, refute_cause='time limit')
        if r['rc']:
            return dict(row, refute_cause='the contract does not compile: ' + r['out'][-300:])
    body = re.sub(r'^import .*$', '', text, flags=re.M)
    lst = lambda xs: '[' + ', '.join(map(str, xs)) + ']'
    src = f'''import Wasm2Lean
import Wasm2Lean.Contract.Refute
import Contract
{body}
open Wasm2Lean Wasm2Lean.Contract
-- `{i}.refuted`: the file with SHA-256 {hashlib.sha256(data).hexdigest()} breaks the contract {i} on the input below
refute_contract R_{i} M_{i} "{os.path.abspath(wasm)}" {ex[fn][1]} {hb} {pk} {ret} {i} "{fn}" {lst(scalars)} [{', '.join(lst(x) for x in regions)}]{' +verbose' if verbose else ''}{options}
'''
    open(os.path.join(out, 'Proof.lean'), 'w').write(src)
    with clock.stage('refute'):
        r = clock.lean(['-M', '5500', '-j', '2', '-s', '1000000', '-o', os.path.join(out, 'Proof.olean'), os.path.join(out, 'Proof.lean')], out, path, env=clock.prover())
    row['refute_seconds'] = round(r['wall'], 1)
    row['refute_rss_mb'] = r.get('rss_mb')
    open(os.path.join(out, 'lean.log'), 'w').write(r['out'])
    errs = re.findall(r'error[^:]*: (.*?)(?=\n\S*Proof.lean|\Z)', r['out'], re.S)
    if r.get('timed_out'):
        return dict(row, refute_cause='time limit')
    if r['rc']:
        return dict(row, refute_cause=' '.join((errs[0] if errs else r['out'][-300:]).split())[:300])
    with clock.stage('check'):
        v, r = judge(wasm, cdir, out, refuted=True, clock=clock)
    open(os.path.join(out, 'check.log'), 'w').write(r['out'])
    row['refute_parts'] = {'proof': [row['refute_seconds'], row['refute_rss_mb']], 'check': [round(r['wall'], 1), r.get('rss_mb')]}
    row['refute_seconds'] = round(row['refute_seconds'] + r['wall'], 1)
    row['refute_rss_mb'] = max(row['refute_rss_mb'] or 0, r.get('rss_mb') or 0)
    if r.get('timed_out'):
        row['refute_cause'] = 'time limit in the separate check'
    elif v.get('label') == 'refuted':
        row.update(lean_refuted=True, refute_axioms=v['axioms'])
    else:
        row['refute_cause'] = 'the separate check refused the proof: ' + v['refused'][:300]
    return row


def build_prover():
    """Bring the compiled prover and the separate check up to date with their sources.  Lake compares them and builds what differs, which takes about a
    second when nothing does.  That compiled files exist is not enough: a check that was built from older sources asks for less."""
    want = [os.path.join(LIB, 'Wasm2Lean', 'Contract', f) for f in ('Auto.olean', 'Check.olean', 'Refute.olean')]
    pool = os.environ.get('LEAN_BIN')
    lake = os.path.join(pool, 'lake') if pool else shutil.which('lake')
    if not lake:
        sys.exit('wasm2lean: `lake` not found; install elan and run `wasm2lean setup`')
    if not all(map(os.path.exists, want)):
        print('building the contract prover (once, about two minutes)', file=sys.stderr)
    r = subprocess.run([lake, 'build', 'Wasm2Lean', 'Wasm2Lean.Contract.Auto', 'Wasm2Lean.Contract.Check', 'Wasm2Lean.Contract.Refute'], cwd=LEAN_DIR,
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    if r.returncode:
        sys.exit('wasm2lean: the contract prover does not build:\n' + r.stdout[-3000:])


def find_kit(cdir):
    """CC2Lean.lean next to the contract, or in the `kit` of its cohort"""
    for p in (os.path.join(cdir, 'CC2Lean.lean'), os.path.join(cdir, '..', '..', '..', 'kit', 'lean', 'CC2Lean.lean')):
        if os.path.exists(p):
            return os.path.abspath(p)


def main(argv):
    import argparse
    ap = argparse.ArgumentParser(prog='wasm2lean prove contract', description=__doc__,
                                 epilog='exit status: 0 when the contract is proved without conditions, 1 when it is not (the output says why), 2 for a usage error')
    ap.add_argument('wasm')
    ap.add_argument('contract', help='directory with contract.json and Contract.lean')
    ap.add_argument('--kit', help='CC2Lean.lean, the vocabulary of contracts (default: next to the contract, or the kit of its cohort)')
    ap.add_argument('-d', '--dir', help='where to write the Lean files')
    ap.add_argument('--timeout', type=int, default=300, help='seconds for proof, search, refutation and the separate check together')
    ap.add_argument('--report')
    ap.add_argument('--no-search', action='store_true', help='do not look for a counterexample when the proof fails')
    ap.add_argument('-v', '--verbose', action='store_true')
    a = ap.parse_args(argv)
    cdir = os.path.abspath(a.contract)
    kit = a.kit or find_kit(cdir)
    for p in (a.wasm, os.path.join(cdir, 'contract.json'), os.path.join(cdir, 'Contract.lean')):
        if not os.path.exists(p):
            ap.error('no such file: %s' % p)
    if not kit:
        ap.error('no CC2Lean.lean found; name it with --kit')
    build_prover()
    out = os.path.abspath(a.dir or 'proof-' + os.path.basename(cdir))
    from . import counterexample
    row = counterexample.decide(a.wasm, cdir, os.path.abspath(kit), out, a.timeout, not a.no_search, a.verbose)
    print(json.dumps(row, indent=1))
    if a.report:
        json.dump(row, open(a.report, 'w'), indent=1)
    if a.verbose and os.path.exists(os.path.join(out, 'lean.log')):      # no proof attempt, no log
        print(open(os.path.join(out, 'lean.log')).read()[:20000])
    return 0 if row['label'] == 'unconditional' else 1


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
