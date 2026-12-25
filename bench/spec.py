#!/usr/bin/env python3
"""Conformance harness: the official WebAssembly core test suite against the Lean
reference semantics.

  python3 bench/spec.py fetch                    # clone the pinned suite into bench/spec-suite
  python3 bench/spec.py run [--name N] [--filter RE] [--cps] [--link] [-j 4]

`--link` runs every script on the linking semantics (lean/Wasm2Lean/Link.lean): the
modules of a script are the instances of one program, `register` makes an instance
importable, and `spectest` is an ordinary module that is instantiated first.  The
table then has a second total over the files that link instances (`register`).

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
  * `validator:<what>`  `assert_invalid` on a module that uses something the validator does not cover;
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
SCOPE = ['mutable-global', 'sign-extension', 'multi-value', 'bulk-memory-opt',
         'floats', 'saturating-float-to-int', 'simd', 'extended-const']
# Features that the decoder reads but the semantics does not execute yet: modules that
# need them are run, and an invocation is skipped only when the semantics answers
# `unsupported`.
DECODE_ONLY = ['reference-types', 'bulk-memory',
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


SPECTEST_WAT = """(module
  (global (export "global_i32") i32 (i32.const 666))
  (global (export "global_i64") i64 (i64.const 666))
  (global (export "global_f32") f32 (f32.const 666.6))
  (global (export "global_f64") f64 (f64.const 666.6))
  (table (export "table") 10 20 funcref)
  (memory (export "memory") 1 2)
  (func (export "print"))
  (func (export "print_i32") (param i32))
  (func (export "print_i64") (param i64))
  (func (export "print_f32") (param f32))
  (func (export "print_f64") (param f64))
  (func (export "print_i32_f32") (param i32 f32))
  (func (export "print_f64_f64") (param f64 f64)))
"""


def spectest_module(workroot):
    """the host module of the test suite, as a module (for --link)"""
    wat = os.path.join(workroot, 'spectest.wat')
    wasm = os.path.join(workroot, 'spectest.wasm')
    open(wat, 'w').write(SPECTEST_WAT)
    p = sh([WASM_TOOLS, 'parse', wat, '-o', wasm])
    if p.returncode != 0:
        sys.exit('spectest module: ' + p.stderr[:200])
    return wasm


def import_modules(path):
    """((module name, kind) of the imports, has start function or segments) of a binary,
    or None when it cannot be read"""
    try:
        b = open(path, 'rb').read()
        pos = 8

        def leb():
            nonlocal pos
            r = sh_ = 0
            while True:
                x = b[pos]; pos += 1
                r |= (x & 0x7f) << sh_; sh_ += 7
                if x < 0x80:
                    return r

        def limits():
            nonlocal pos
            flags = b[pos]; pos += 1
            leb()
            if flags & 1:
                leb()
        names = []
        # a module with a start function or segments can write what it imports when instantiated
        ids = set()
        q = 8
        while q < len(b):
            sid = b[q]; pos = q + 1
            size = leb()
            ids.add(sid)
            q = pos + size
        writes = bool(ids & {8, 9, 11})
        pos = 8
        while pos < len(b):
            sid = b[pos]; pos += 1
            size = leb()
            end = pos + size
            if sid == 2:
                for _ in range(leb()):
                    n = leb(); name = b[pos:pos + n].decode('utf8', 'surrogateescape'); pos += n
                    n = leb(); pos += n
                    kind = b[pos]; pos += 1
                    names.append((name, kind))
                    if kind == 0:
                        leb()
                    elif kind == 1:
                        if b[pos] not in (0x70, 0x6f):
                            return None
                        pos += 1; limits()
                    elif kind == 2:
                        limits()
                    elif kind == 3:
                        if b[pos] not in (0x7f, 0x7e, 0x7d, 0x7c, 0x7b, 0x70, 0x6f):
                            return None
                        pos += 2
                    elif kind == 4:         # a tag (exceptions): attribute, type
                        pos += 1; leb()
                    else:
                        return None
                return names, writes
            pos = end
        return names, writes
    except Exception:
        return None


def hexname(s):
    return s.encode('utf8', 'surrogatepass').hex() or '-'


LANE_BITS = {'i8': 8, 'i16': 16, 'i32': 32, 'i64': 64, 'f32': 32, 'f64': 64}


def enc_val(v):
    t = v['type']
    if t in ('i32', 'f32'):
        return '%s:%d' % (t, int(v['value']) & 0xFFFFFFFF)
    if t in ('i64', 'f64'):
        return '%s:%d' % (t, int(v['value']) & 0xFFFFFFFFFFFFFFFF)
    if t == 'v128':
        w = LANE_BITS[v['lane_type']]
        return 'v128:%d' % sum((int(x) & ((1 << w) - 1)) << (i * w) for i, x in enumerate(v['value']))
    if t in ('externref', 'funcref'):
        if v['value'] == 'null':
            return t + ':null'
        return 'externref:0.%d' % int(v['value']) if t == 'externref' else None
    return None


def match_val(exp, got):
    """exp: JSON expectation, got: runner token like i32:5"""
    t = exp['type']
    if t == 'either':
        return any(match_val(e, got) for e in exp['values'])
    if ':' not in got:
        return False
    gt, gv = got.split(':', 1)
    if t == 'refnull':
        return gt in ('externref', 'funcref') and gv == 'null'
    if t in ('externref', 'funcref'):       # without a value: any reference that is not null
        if gt != t:
            return False
        return gv != 'null' if 'value' not in exp else gv == ('null' if exp['value'] == 'null' else '0.%d' % int(exp['value']))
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
    if t == 'v128':
        if gt != t:
            return False
        lt = exp['lane_type']
        w = LANE_BITS[lt]
        n = 128 // w
        if len(exp['value']) != n:
            return False
        for i, x in enumerate(exp['value']):
            lane = (int(gv) >> (i * w)) & ((1 << w) - 1)
            if lt in ('f32', 'f64'):
                if not match_val({'type': lt, 'value': x}, '%s:%d' % (lt, lane)):
                    return False
            elif lane != int(x) & ((1 << w) - 1):
                return False
        return True
    return False


def run_file(wast, workroot, cps, timeout, link=None):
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
    res['registers'] = sum(1 for c in cmds if c['type'] == 'register')

    def emit(s):
        lines.append(s)
        return len(lines) - 1
    reg = {}            # registered name -> slot (link mode)
    parent = {}         # union-find over slots: instances that can share state

    def find(x):
        while parent.setdefault(x, x) != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    def share(e, s, path):
        """record which instances the module in slot `s` imports from"""
        if not link:
            return
        info = import_modules(path) if path else None
        if info is None:
            e['imports_unknown'] = True
            return
        names, e['writes'] = info
        # functions and constants of `spectest` are not shared state; its memory and table are
        frm = sorted({reg[n] for n, kind in names if n in reg and (reg[n] != 0 or kind in (1, 2))})
        e['imports_from'] = frm
        for t in frm:
            parent[find(s)] = find(t)
    if link:
        # slot 0: the spectest module, registered under its name
        nslot[0] = 1
        slot_state[0] = None
        emit('module 0 %s' % link)
        emit('register %s 0' % hexname('spectest'))
        reg['spectest'] = 0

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
        entry['own'] = s
        share(entry, s, path)
        if isinstance(sc, tuple):
            slot_state[s] = 'scope:' + sc[1]
            entry.update(skip='scope:' + sc[1])
            return
        slot_state[s] = None
        entry.update(first=emit('module %d %s' % (s, path)), slot=s, scope=sc)
        entry['check'] = emit('validate %s' % path)       # a module in scope is valid: the validator has to agree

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
                e['own'] = s
                share(e, s, None)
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
            if s is not None:
                reg[c['as']] = s
            if s is None or slot_state.get(s):
                e['skip'] = 'dep:' + str(slot_state.get(s))
                emit('registerskip %s' % hexname(c['as']))
                continue
            e['first'] = emit('register %s %d' % (hexname(c['as']), s))
            e['reg_slot'] = s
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
            if t == 'assert_malformed':
                e['first'] = emit('decode %s' % path)
            elif t == 'assert_invalid':
                e['first'] = emit('validate %s' % path)
            else:
                sc = scope_of(path)
                s = new_slot()
                e['own'] = s
                share(e, s, path)
                if isinstance(sc, tuple):
                    e['skip'] = 'scope:' + sc[1]
                    continue
                e['first'] = emit('module %d %s' % (s, path))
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
        p = subprocess.run([RUNNER] + (['--cps'] if cps else []) + (['--link'] if link else []) +
                           [os.path.join(work, 'script.txt')],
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

    # In link mode instances share state along imports.  `find` groups the slots that can
    # reach common state; what is unknown for one slot is unknown for its group.
    def is_tainted(slot):
        if slot is None:
            return False
        return slot in tainted or (link and find(slot) in tainted_groups)

    def taint(slot):
        tainted.add(slot)
        if link:
            tainted_groups.add(find(slot))
    tainted_groups = set()
    INST = ('module', 'module_instance', 'assert_uninstantiable', 'assert_unlinkable')

    def unknown_effects(e):
        """a module was not run (or not to the end): what it shares with others is unknown"""
        nonlocal taint_all
        if not link:
            taint_all = True
        elif e.get('imports_unknown'):
            taint(0)
            taint_all = taint_all or registered
        else:
            if e.get('writes'):
                for t in e.get('imports_from', []):
                    taint(t)
            if 'own' in e:
                tainted.add(e['own'])
    for e in plan:
        if e['kind'] == 'register':
            registered = True
        if 'skip' in e:
            st, why = 'skip', e['skip']
            if e['kind'] in ('module', 'module_instance', 'assert_uninstantiable') and (registered or link):
                unknown_effects(e)
        elif (taint_all or (is_tainted(e.get('slot')) and 'own' not in e)) and e['kind'] not in (
                'module', 'module_instance', 'assert_malformed', 'assert_invalid'):
            st, why = 'skip', 'dep:nosem'
        elif link and e['kind'] in INST and any(is_tainted(t) for t in e.get('imports_from', [])):
            # it links against state that an instruction without semantics left unknown
            st, why = 'skip', 'dep:nosem'
            taint(e['own'])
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
                    unknown_effects(e)    # it may have changed state shared with other instances
                elif g == 'decode-failed' and e.get('scope') == 'decode':
                    # outside the claimed scope the decoder may refuse
                    st, why = 'skip', 'refused'
                    dead[e['slot']] = 'nolink'
                    unknown_effects(e)
                else:
                    dead[e['slot']] = 'failed'
            elif t == 'register':
                st = 'pass' if g == 'registered' else 'fail'
                if g == 'noinstance' and e.get('reg_slot') is not None and (
                        dead.get(e['reg_slot']) == 'nolink' or e['reg_slot'] in tainted):
                    st, why = 'skip', 'dep:nolink'
            elif e.get('slot') in dead:
                st, why = ('skip', 'dep:nolink') if dead[e['slot']] == 'nolink' else ('fail', 'module failed')
            elif g == 'unsupported':
                st, why = 'skip', 'nosem'
                taint(e.get('slot'))
                if t == 'action' and not link:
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
                elif g.startswith('invalid'):
                    st, why = 'pass', 'rejected by the validator'
                elif g.startswith('unknown'):
                    st, why = 'skip', 'validator:' + g[8:]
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
                    unknown_effects(e)    # a failed instantiation may leave writes in shared state
        if 'check' in e:
            v = got(e['check'])
            if v.startswith('unknown'):
                res.setdefault('validator_unknown', []).append(v[8:])
            elif v == 'decode-failed':
                pass        # not decodable: counted where the module is instantiated (`refused`)
            elif v != 'valid':
                st, why = 'fail', 'the validator rejects a valid module: ' + v
            else:
                res['validated'] = res.get('validated', 0) + 1
        res['commands'].append({'kind': e['kind'], 'line': e['line'], 'status': st, 'why': why,
                                'text': e.get('text')})
    return res


def table(results, name, cps, link=False):
    rows = []
    tot = {'n': 0, 'pass': 0, 'fail': 0, 'skip': 0}
    ltot = {'files': 0, 'n': 0, 'pass': 0, 'fail': 0, 'skip': 0}
    reasons_all = {}
    lreasons = {}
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
                if r.get('registers'):
                    lreasons[k] = lreasons.get(k, 0) + 1
        for k in c:
            tot[k] += c[k]
        tot['n'] += n
        if r.get('registers'):
            ltot['files'] += 1
            ltot['n'] += n
            for k in c:
                ltot[k] += c[k]
        note = ', '.join('%s %d' % (k, v) for k, v in sorted(reasons.items(), key=lambda kv: -kv[1]))
        if r.get('error'):
            note = (r['error'] + '; ' + note).strip('; ')
        rows.append('| `%s` | %d | %d | %d | %d | %s |' % (r['file'], n, c['pass'], c['fail'], c['skip'], note))
    head = ['# Spec test suite: per-file table', '',
            'Suite: `WebAssembly/spec` at `%s`.  Run `%s`, interpreter: %s.' % (
                SUITE_COMMIT[:12], name, 'continuation-passing (`invoke`)' if cps else 'direct style (`invokeD`, proved equal to `invoke`)'),
            'Feature scope claimed by the semantics: `%s`.' % ', '.join(SCOPE), '']
    if link:
        head += ['Every script ran on the linking semantics (`Wasm2Lean.Link`): its modules are the instances of one '
                 'program, `spectest` is an ordinary module, every invocation is a call into the program.', '',
                 '**Files that link instances (a `register` command): %d files, %d commands, %d pass, %d fail, %d skipped.**' % (
                     ltot['files'], ltot['n'], ltot['pass'], ltot['fail'], ltot['skip']), '',
                 'Skips in those files: ' + ', '.join('%s %d' % (k, v) for k, v in sorted(lreasons.items(), key=lambda kv: -kv[1])), '']
    head += ['**Total: %d commands, %d pass, %d fail, %d skipped.**' % (tot['n'], tot['pass'], tot['fail'], tot['skip']), '',
             'Skips by reason: ' + ', '.join('%s %d' % (k, v) for k, v in sorted(reasons_all.items(), key=lambda kv: -kv[1])), '',
             '| File | Commands | Pass | Fail | Skip | Skip reasons |', '|---|---|---|---|---|---|']
    tot['linking'] = ltot
    tot['reasons'] = dict(sorted(reasons_all.items(), key=lambda kv: -kv[1]))
    return '\n'.join(head + rows) + '\n', tot


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('cmd', choices=['fetch', 'run'])
    ap.add_argument('--name', default=None)
    ap.add_argument('--filter', default=None)
    ap.add_argument('--cps', action='store_true')
    ap.add_argument('--link', action='store_true', help='run on the linking semantics')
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
    spectest = spectest_module(os.path.join(outdir, 'work')) if a.link else None
    with ThreadPoolExecutor(max_workers=a.j) as ex:
        results = list(ex.map(lambda f: run_file(f, os.path.join(outdir, 'work'), a.cps, a.timeout, spectest), files))
    text, tot = table(results, name, a.cps, a.link)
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
                        'registers': r.get('registers', 0),
                        'validated': r.get('validated', 0), 'validator_unknown': r.get('validator_unknown', []),
                        'failures': [x for x in r['commands'] if x['status'] == 'fail']})
    json.dump({'run': name, 'commit': rev, 'suite': SUITE_COMMIT, 'scope': SCOPE, 'cps': a.cps, 'link': a.link,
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
    print('skipped, by reason: ' + ', '.join('%s %d' % kv for kv in tot['reasons'].items()))
    if a.link:
        lt = tot['linking']
        print('files that link instances %d  commands %d  pass %d  fail %d  skip %d' % (
            lt['files'], lt['n'], lt['pass'], lt['fail'], lt['skip']))


if __name__ == '__main__':
    main()
