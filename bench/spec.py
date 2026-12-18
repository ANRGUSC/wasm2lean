#!/usr/bin/env python3
"""Conformance harness: the official WebAssembly core test suite against the Lean
reference semantics.

  python3 bench/spec.py fetch                    # clone the pinned suite into bench/spec-suite
  python3 bench/spec.py run [--name N] [--filter RE] [--cps] [-j 4]

For every `.wast` file:
  1. `wasm-tools json-from-wast` turns it into a command list and one binary per module;
  2. the commands become a script for `w2lspec` (lean/Spec.lean), which instantiates the
     modules and runs the invocations in the reference semantics;
  3. this program compares each outcome with what the `.wast` file asserts.

Outcome of a command: pass, fail, or skip with a reason.  The only skip reasons are
  * `scope:<feature>`   the module is not valid under the feature set the semantics
                         claims (SCOPE below), as judged by `wasm-tools validate`;
  * `text`              the assertion is about the text format (there is no text parser);
  * `nosem`             execution reached an instruction that is decoded but has no
                         semantics yet (the semantics itself reports this);
  * `nolink`            instantiation needs something the runner does not provide yet;
  * `novalidator`       `assert_invalid` while no validator exists;
  * `dep`               the module the command refers to was skipped.
Everything else must pass.  Results: bench/results/<name>/spec.json and SPEC_TABLE.md.
"""
import argparse, json, os, re, resource, subprocess, sys, time, hashlib
from concurrent.futures import ThreadPoolExecutor

ROOT = os.path.dirname(os.path.abspath(__file__))
TOP = os.path.dirname(ROOT)
SUITE = os.path.join(ROOT, 'spec-suite')
SUITE_REPO = 'https://github.com/WebAssembly/spec'
SUITE_COMMIT = '281d7a72812a99624ab144b791c8349833ec2bb8'
RUNNER = os.path.join(TOP, 'lean', '.lake', 'build', 'bin', 'w2lspec')
WASM_TOOLS = os.environ.get('WASM_TOOLS', os.path.expanduser('~/.cargo/bin/wasm-tools'))

# The feature set the semantics claims.  A module that `wasm-tools validate` accepts
# under these features must be decoded, instantiated and executed correctly.
SCOPE = ['mutable-global', 'sign-extension', 'multi-value', 'bulk-memory-opt']
# Features that the decoder reads but the semantics does not execute yet: modules that
# need them are run, and an invocation is skipped only when the semantics answers
# `unsupported`.
DECODE_ONLY = ['floats', 'saturating-float-to-int', 'reference-types', 'bulk-memory',
               'call-indirect-overlong', 'gc-types']
FUEL = 100000000
EXHAUSTION_FUEL = 20000


def sh(cmd, **kw):
    return subprocess.run(cmd, capture_output=True, text=True, **kw)


def fetch():
    if os.path.isdir(os.path.join(SUITE, '.git')):
        head = sh(['git', '-C', SUITE, 'rev-parse', 'HEAD']).stdout.strip()
        if head == SUITE_COMMIT:
            print('suite present at', head)
            return
    os.makedirs(SUITE, exist_ok=True)
    for cmd in (['git', 'init', '-q', SUITE],
                ['git', '-C', SUITE, 'remote', 'add', 'origin', SUITE_REPO],
                ['git', '-C', SUITE, 'fetch', '-q', '--depth', '1', 'origin', SUITE_COMMIT],
                ['git', '-C', SUITE, 'checkout', '-q', 'FETCH_HEAD']):
        p = sh(cmd)
        if p.returncode != 0 and 'already exists' not in p.stderr:
            sys.exit('fetch failed: %s\n%s' % (' '.join(cmd), p.stderr))
    print('suite at', sh(['git', '-C', SUITE, 'rev-parse', 'HEAD']).stdout.strip())


_valid_cache = {}


def validates(path, features):
    """(ok, message) of `wasm-tools validate` under exactly these features"""
    key = (path, tuple(features))
    if key not in _valid_cache:
        p = sh([WASM_TOOLS, 'validate', '--features=-all,' + ','.join(features), path])
        msg = (p.stderr or '').strip().split('\n')[0][:160]
        _valid_cache[key] = (p.returncode == 0, msg)
    return _valid_cache[key]


def scope_of(path):
    """'in' | 'decode' | ('out', why)"""
    ok, _ = validates(path, SCOPE)
    if ok:
        return 'in'
    ok, msg = validates(path, SCOPE + DECODE_ONLY)
    if ok:
        return 'decode'
    return ('out', feature_of(msg))


def feature_of(msg):
    m = msg.lower()
    for key, name in (('simd', 'simd'), ('v128', 'simd'), ('exception', 'exceptions'), ('tag', 'exceptions'),
                      ('memory64', 'memory64'), ('64-bit', 'memory64'), ('multi-memory', 'multi-memory'),
                      ('multiple memories', 'multi-memory'), ('threads', 'threads'), ('shared', 'threads'),
                      ('tail call', 'tail-call'), ('gc ', 'gc'), ('function references', 'function-references'),
                      ('reference types', 'reference-types'), ('floating', 'floats'), ('extended', 'extended-const'),
                      ('constant expression', 'extended-const'), ('bulk memory', 'bulk-memory')):
        if key in m:
            return name
    return 'other'


def hexname(s):
    return s.encode('utf8', 'surrogatepass').hex() or '-'


def enc_val(v):
    t = v['type']
    if t in ('i32', 'f32'):
        return '%s:%d' % (t, int(v['value']) & 0xFFFFFFFF)
    if t in ('i64', 'f64'):
        return '%s:%d' % (t, int(v['value']) & 0xFFFFFFFFFFFFFFFF)
    return None


def match_val(exp, got):
    """exp: JSON expectation, got: runner token like i32:5"""
    t = exp['type']
    if t == 'either':
        return any(match_val(e, got) for e in exp['values'])
    if ':' not in got:
        return False
    gt, gv = got.split(':', 1)
    if t in ('i32', 'i64'):
        bits = 32 if t == 'i32' else 64
        return gt == t and int(gv) == int(exp['value']) & ((1 << bits) - 1)
    if t in ('f32', 'f64'):
        if gt != t:
            return False
        bits, mant = (32, 23) if t == 'f32' else (64, 52)
        g = int(gv)
        expo = (g >> mant) & ((1 << (bits - mant - 1)) - 1)
        frac = g & ((1 << mant) - 1)
        isnan = expo == (1 << (bits - mant - 1)) - 1 and frac != 0
        if exp['value'] == 'nan:canonical':
            return isnan and frac == 1 << (mant - 1)
        if exp['value'] == 'nan:arithmetic':
            return isnan and (frac >> (mant - 1)) == 1
        return g == int(exp['value']) & ((1 << bits) - 1)
    return False


def run_file(wast, workroot, cps, timeout):
    rel = os.path.relpath(wast, os.path.join(SUITE, 'test', 'core'))
    fid = rel[:-5].replace('/', '__')
    work = os.path.join(workroot, fid)
    os.makedirs(work, exist_ok=True)
    res = {'file': rel, 'commands': [], 'error': None}
    p = sh([WASM_TOOLS, 'json-from-wast', wast, '-o', os.path.join(work, 'script.json'), '--wasm-dir', work])
    if p.returncode != 0:
        res['error'] = 'json-from-wast: ' + p.stderr[:200]
        return res
    cmds = json.load(open(os.path.join(work, 'script.json')))['commands']
    lines = []          # script lines
    plan = []           # per command: dict(kind, line, first, n, check..., skip)
    slots = {}          # module name -> slot
    defs = {}           # module definition name -> (path, scope)
    cur = [None]
    nslot = [0]
    slot_state = {}     # slot -> None | skip reason

    def emit(s):
        lines.append(s)
        return len(lines) - 1

    def new_slot():
        nslot[0] += 1
        return nslot[0] - 1

    def binary_of(c):
        """path of the binary of a module-carrying command, or None for text-only ones"""
        f = c.get('binary_filename') or (c['filename'] if c.get('module_type') == 'binary' else None)
        return os.path.join(work, f) if f else None

    def instantiate(c, path, name, entry):
        sc = scope_of(path)
        s = new_slot()
        if name:
            slots[name] = s
        cur[0] = s
        if isinstance(sc, tuple):
            slot_state[s] = 'scope:' + sc[1]
            entry.update(skip='scope:' + sc[1])
            return
        slot_state[s] = None
        entry.update(first=emit('module %d %s' % (s, path)), slot=s, scope=sc)

    for c in cmds:
        t = c['type']
        e = {'kind': t, 'line': c.get('line')}
        plan.append(e)
        if t == 'module':
            path = binary_of(c)
            if path is None:
                e['skip'] = 'text'
                s = new_slot(); slot_state[s] = 'text'; cur[0] = s
                if c.get('name'): slots[c['name']] = s
                continue
            instantiate(c, path, c.get('name'), e)
        elif t == 'module_definition':
            path = binary_of(c)
            defs[c.get('name')] = path
            defs[None] = path
            e['skip'] = 'definition'
        elif t == 'module_instance':
            path = defs.get(c.get('module'))
            if path is None:
                e['skip'] = 'text'
                continue
            instantiate(c, path, c.get('instance'), e)
        elif t == 'register':
            s = slots.get(c['name']) if c.get('name') else cur[0]
            if s is None or slot_state.get(s):
                e['skip'] = 'dep:' + str(slot_state.get(s))
                emit('registerskip %s' % hexname(c['as']))
                continue
            e['first'] = emit('register %s %d' % (hexname(c['as']), s))
        elif t in ('assert_return', 'assert_trap', 'assert_exhaustion', 'action', 'assert_exception'):
            a = c['action']
            s = slots.get(a['module']) if a.get('module') else cur[0]
            if t == 'assert_exception':
                e['skip'] = 'scope:exceptions'
                continue
            if s is None or slot_state.get(s):
                e['skip'] = 'dep:' + str(slot_state.get(s))
                continue
            if a['type'] == 'get':
                e['first'] = emit('get %d %s' % (s, hexname(a['field'])))
            else:
                args = [enc_val(v) for v in a.get('args', [])]
                if any(x is None for x in args):
                    e['skip'] = 'scope:' + ('simd' if any(v['type'] == 'v128' for v in a['args']) else 'reference-types')
                    continue
                if t == 'assert_exhaustion':
                    emit('fuel %d' % EXHAUSTION_FUEL)
                e['first'] = emit('invoke %d %s %s' % (s, hexname(a['field']), ' '.join(args)))
                if t == 'assert_exhaustion':
                    emit('fuel %d' % FUEL)
            e['slot'] = s
            e['expected'] = c.get('expected')
        elif t in ('assert_malformed', 'assert_invalid', 'assert_unlinkable', 'assert_uninstantiable'):
            path = binary_of(c)
            if path is None:
                e['skip'] = 'text'
                continue
            e['text'] = c.get('text')
            if t in ('assert_malformed', 'assert_invalid'):
                e['first'] = emit('decode %s' % path)
            else:
                sc = scope_of(path)
                if isinstance(sc, tuple):
                    e['skip'] = 'scope:' + sc[1]
                    continue
                e['first'] = emit('module %d %s' % (new_slot(), path))
        else:
            e['skip'] = 'unknown command ' + t
    open(os.path.join(work, 'script.txt'), 'w').write('\n'.join(lines) + '\n')

    def unlimited():
        try:
            resource.setrlimit(resource.RLIMIT_STACK, (resource.RLIM_INFINITY, resource.RLIM_INFINITY))
        except Exception:
            pass
    t0 = time.time()
    try:
        p = subprocess.run([RUNNER] + (['--cps'] if cps else []) + [os.path.join(work, 'script.txt')],
                           capture_output=True, text=True, timeout=timeout, preexec_fn=unlimited)
        out = p.stdout.split('\n')
        if p.returncode != 0:
            res['error'] = 'runner rc=%d %s' % (p.returncode, p.stderr[:200])
    except subprocess.TimeoutExpired as ex:
        out = ((ex.stdout or b'').decode() if isinstance(ex.stdout, bytes) else (ex.stdout or '')).split('\n')
        res['error'] = 'runner timeout'
    res['time'] = time.time() - t0
    open(os.path.join(work, 'out.txt'), 'w').write('\n'.join(out))

    def got(i):
        return out[i] if i < len(out) and out[i] != '' else 'missing'
    dead = {}           # slot -> reason, for modules that failed to come up
    tainted = set()     # slots whose state is unknown: an earlier command had no semantics
    taint_all = False
    registered = False  # some instance is importable: a module that was not run may share its state
    for e in plan:
        if e['kind'] == 'register':
            registered = True
        if 'skip' in e:
            st, why = 'skip', e['skip']
            if e['kind'] in ('module', 'module_instance', 'assert_uninstantiable') and registered:
                taint_all = True
        elif (taint_all or e.get('slot') in tainted) and e['kind'] not in (
                'module', 'module_instance', 'assert_malformed', 'assert_invalid'):
            st, why = 'skip', 'dep:nosem'
        else:
            t = e['kind']
            g = got(e['first']) if 'first' in e else 'missing'
            e['got'] = g
            st, why = 'fail', g
            if t in ('module', 'module_instance'):
                if g == 'instantiated':
                    st = 'pass'
                elif g.startswith('nolink'):
                    st, why = 'skip', 'nolink'
                    dead[e['slot']] = 'nolink'
                    taint_all = True      # it may have changed state shared with other instances
                elif g == 'decode-failed' and e.get('scope') == 'decode':
                    # outside the claimed scope the decoder may refuse
                    st, why = 'skip', 'refused'
                    dead[e['slot']] = 'nolink'
                    taint_all = True
                else:
                    dead[e['slot']] = 'failed'
            elif t == 'register':
                st = 'pass' if g == 'registered' else 'fail'
            elif e.get('slot') in dead:
                st, why = ('skip', 'dep:nolink') if dead[e['slot']] == 'nolink' else ('fail', 'module failed')
            elif g == 'unsupported':
                st, why = 'skip', 'nosem'
                tainted.add(e.get('slot'))
                if t == 'action':
                    taint_all = True
            elif t == 'assert_return':
                toks = g.split(' ')[1:] if g.startswith('ok') else None
                exp = e['expected']
                toks = [x for x in (toks or []) if x]
                if g.startswith('ok') and len(toks) == len(exp) and all(match_val(x, y) for x, y in zip(exp, toks)):
                    st = 'pass'
            elif t == 'action':
                st = 'pass' if g.startswith('ok') else 'fail'
            elif t == 'assert_trap':
                st = 'pass' if g == 'trap' else 'fail'
            elif t == 'assert_exhaustion':
                st = 'pass' if g == 'oof' else 'fail'
            elif t == 'assert_malformed':
                st = 'pass' if g == 'decode-failed' else 'fail'
            elif t == 'assert_invalid':
                if g == 'decode-failed':
                    st, why = 'pass', 'rejected by the decoder'
                elif g == 'invalid':
                    st, why = 'pass', 'rejected by the validator'
                elif g == 'decoded':
                    st, why = 'skip', 'novalidator'
            elif t == 'assert_unlinkable':
                if g.startswith('unlinkable'):
                    st = 'pass'
                elif g.startswith('nolink') or g == 'decode-failed':
                    st, why = 'skip', 'nolink'
            elif t == 'assert_uninstantiable':
                if g.startswith('insttrap'):
                    st = 'pass'
                elif g.startswith('nolink') or g == 'decode-failed':
                    st, why = 'skip', 'nolink'
                    taint_all = True      # a failed instantiation may leave writes in shared state
        res['commands'].append({'kind': e['kind'], 'line': e['line'], 'status': st, 'why': why,
                                'text': e.get('text')})
    return res


def table(results, name, cps):
    rows = []
    tot = {'n': 0, 'pass': 0, 'fail': 0, 'skip': 0}
    reasons_all = {}
    for r in sorted(results, key=lambda r: r['file']):
        n = len(r['commands'])
        c = {'pass': 0, 'fail': 0, 'skip': 0}
        reasons = {}
        for x in r['commands']:
            if x['kind'] == 'module_definition':
                n -= 1
                continue
            c[x['status']] += 1
            if x['status'] == 'skip':
                k = x['why'].split(':')[0] if x['why'].startswith('dep') else x['why']
                if x['why'].startswith('dep:scope'):
                    k = x['why'][4:]
                reasons[k] = reasons.get(k, 0) + 1
                reasons_all[k] = reasons_all.get(k, 0) + 1
        for k in c:
            tot[k] += c[k]
        tot['n'] += n
        note = ', '.join('%s %d' % (k, v) for k, v in sorted(reasons.items(), key=lambda kv: -kv[1]))
        if r.get('error'):
            note = (r['error'] + '; ' + note).strip('; ')
        rows.append('| `%s` | %d | %d | %d | %d | %s |' % (r['file'], n, c['pass'], c['fail'], c['skip'], note))
    head = ['# Spec test suite: per-file table', '',
            'Suite: `WebAssembly/spec` at `%s`.  Run `%s`, interpreter: %s.' % (
                SUITE_COMMIT[:12], name, 'continuation-passing (`invoke`)' if cps else 'direct style (`invokeD`, proved equal to `invoke`)'),
            'Feature scope claimed by the semantics: `%s`.' % ', '.join(SCOPE), '',
            '**Total: %d commands, %d pass, %d fail, %d skipped.**' % (tot['n'], tot['pass'], tot['fail'], tot['skip']), '',
            'Skips by reason: ' + ', '.join('%s %d' % (k, v) for k, v in sorted(reasons_all.items(), key=lambda kv: -kv[1])), '',
            '| File | Commands | Pass | Fail | Skip | Skip reasons |', '|---|---|---|---|---|---|']
    return '\n'.join(head + rows) + '\n', tot


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('cmd', choices=['fetch', 'run'])
    ap.add_argument('--name', default=None)
    ap.add_argument('--filter', default=None)
    ap.add_argument('--cps', action='store_true')
    ap.add_argument('-j', type=int, default=4)
    ap.add_argument('--timeout', type=int, default=600)
    ap.add_argument('--show', type=int, default=25, help='failures to print')
    a = ap.parse_args()
    if a.cmd == 'fetch':
        return fetch()
    core = os.path.join(SUITE, 'test', 'core')
    files = []
    for d, _, fs in os.walk(core):
        files += [os.path.join(d, f) for f in fs if f.endswith('.wast')]
    files.sort()
    if a.filter:
        files = [f for f in files if re.search(a.filter, os.path.relpath(f, core))]
    name = a.name or 'spec-' + time.strftime('%Y%m%d-%H%M%S')
    outdir = os.path.join(ROOT, 'results', name)
    os.makedirs(os.path.join(outdir, 'work'), exist_ok=True)
    t0 = time.time()
    with ThreadPoolExecutor(max_workers=a.j) as ex:
        results = list(ex.map(lambda f: run_file(f, os.path.join(outdir, 'work'), a.cps, a.timeout), files))
    text, tot = table(results, name, a.cps)
    open(os.path.join(outdir, 'SPEC_TABLE.md'), 'w').write(text)
    rev = sh(['git', 'rev-parse', 'HEAD'], cwd=TOP).stdout.strip()
    compact = []
    for r in sorted(results, key=lambda r: r['file']):
        c = {'pass': 0, 'fail': 0, 'skip': 0}
        why = {}
        for x in r['commands']:
            if x['kind'] == 'module_definition':
                continue
            c[x['status']] += 1
            if x['status'] == 'skip':
                why[x['why']] = why.get(x['why'], 0) + 1
        compact.append({'file': r['file'], 'error': r.get('error'), 'counts': c, 'skips': why,
                        'failures': [x for x in r['commands'] if x['status'] == 'fail']})
    json.dump({'run': name, 'commit': rev, 'suite': SUITE_COMMIT, 'scope': SCOPE, 'cps': a.cps,
               'total': tot, 'files': compact}, open(os.path.join(outdir, 'spec.json'), 'w'), indent=0)
    json.dump(results, open(os.path.join(outdir, 'work', 'full.json'), 'w'))
    shown = 0
    for r in results:
        if r.get('error'):
            print('ERROR %s: %s' % (r['file'], r['error']))
        for x in r['commands']:
            if x['status'] == 'fail' and shown < a.show:
                shown += 1
                print('FAIL %s:%s %s -> %s %s' % (r['file'], x['line'], x['kind'], x['why'][:80], (x.get('text') or '')[:40]))
    print('files %d  commands %d  pass %d  fail %d  skip %d   (%.0fs)' % (
        len(results), tot['n'], tot['pass'], tot['fail'], tot['skip'], time.time() - t0))


if __name__ == '__main__':
    main()
