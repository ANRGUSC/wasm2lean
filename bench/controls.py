#!/usr/bin/env python3
"""Negative controls and stress cases for the certificates.

  python3 bench/controls.py [--name NAME] [--only RE]

Negative controls: a correct lifted file is tampered with in one place; the Lean kernel
must reject exactly the tampered declaration (or, for the one documented exception,
accept).  They guard invariant 2: a lifter bug yields a rejected file, never an accepted
wrong one.  One control is added for every new feature.

Stress cases: inputs on which an earlier version of the checking scheme was exponential
or did not terminate.  They must lift and certify within a time limit.

Exit status 0 when every control behaves as expected.
"""
import argparse, json, os, re, subprocess, sys, time
ROOT = os.path.dirname(os.path.abspath(__file__))
TOP = os.path.dirname(ROOT)
sys.path.insert(0, TOP)
sys.path.insert(0, ROOT)
from wasm2lean.lift import ModuleLifter, byte_list      # noqa: E402
from wasm2lean import wasmparse                         # noqa: E402
import run as R                                         # noqa: E402

CTL = os.path.join(ROOT, 'build', 'controls')
STRESS_LIMIT = 120


def lean(src, ns, timeout=600):
    """-> (output, seconds, set of declarations with an error, timed_out)"""
    os.makedirs(R.GEN, exist_ok=True)
    path = os.path.join(R.GEN, ns + '.lean')
    open(path, 'w').write(src)
    env = dict(os.environ, LEAN_PATH=os.path.join(R.LEAN_DIR, '.lake', 'build', 'lib', 'lean'))
    t0 = time.time()
    try:
        p = subprocess.run([os.path.join(R.LEAN_BIN, 'lean'), path], capture_output=True, text=True, env=env,
                           timeout=timeout, cwd=R.LEAN_DIR, preexec_fn=R.unlimited_stack)
        out, to = p.stdout + p.stderr, False
    except subprocess.TimeoutExpired:
        out, to = '', True
    decl_at = [(i, m.group(1)) for i, line in enumerate(src.split('\n'), 1)
               for m in [re.match(r'(?:theorem|def|defnode)\s+([\w.]+)', line)] if m]
    bad = set()
    for m in re.finditer(r'^[^\n:]*:(\d+):\d+: error', out, re.M):
        ln, name = int(m.group(1)), None
        for i, nm in decl_at:
            if i <= ln:
                name = nm
            else:
                break
        bad.add(name)
    return out, time.time() - t0, bad, to


def audit_clean(out):
    m = re.search(r'w2l_audit theorems=(\d+) axioms=\[(.*?)\] decode_axioms=\[(.*?)\]', out, re.S)
    if not m:
        return False
    axs = set(a.strip() for a in (m.group(2) + ',' + m.group(3)).split(',') if a.strip())
    return axs <= R.STD_AXIOMS


def sections(data):
    """[(id, start, body_start, end)]"""
    r = wasmparse.R(data, 8)
    out = []
    while not r.eof():
        start = r.p
        sid = r.byte()
        size = r.u()
        out.append((sid, start, r.p, r.p + size))
        r.take(size)
    return out


def with_bytes(src, data):
    """the lifted file with another byte string (module literal and equations unchanged)"""
    return re.sub(r'^def bytes : List Nat := .*$', lambda _: 'def bytes : List Nat := ' + byte_list(data), src, count=1, flags=re.M)


def theorems(src, kind):
    """[(name, start, end)] of the theorem blocks of one kind:
       'seg'  segment lemmas (`NAME.seg`, closed by kernel_rfl),
       'eq'   node equations (`NAME.eq`, `NAME.eq_succ`: instances of segment lemmas)"""
    out = []
    for m in re.finditer(r'^theorem ([\w.]+) .*\n.*\n.*:= by .*$', src, re.M):
        name = m.group(1)
        if name == 'decode_eq' or name.startswith('decode.'):
            continue
        is_seg = name.endswith('.seg')
        is_eq = bool(re.search(r'\.n\d+\.(eq|eq_succ)$', name))
        if (kind == 'seg' and is_seg) or (kind == 'eq' and is_eq):
            out.append((name, m.start(), m.end()))
    return out


def mutate_theorem(src, fn, kind):
    """apply fn(rhs)->rhs|None to the right-hand side of the first theorem of that kind where
    it changes something; the proof (after `:= by`) is left alone"""
    for name, a, b in theorems(src, kind):
        t = src[a:b]
        head, sep, tail = t.partition(' =\n')
        rhs, by, proof = tail.rpartition(' := by ')
        new = fn(rhs)
        if new is not None and new != rhs:
            return src[:a] + head + sep + new + by + proof + src[b:], name
    return None, None


def mutate_proof(src, fn):
    """apply fn(proof)->proof|None to the proof of the first node equation where it changes something"""
    for name, a, b in theorems(src, 'eq'):
        t = src[a:b]
        head, by, proof = t.rpartition(' := by ')
        new = fn(proof)
        if new is not None and new != proof:
            return src[:a] + head + by + new + src[b:], name
    return None, None


def controls(src, data, ns):
    """yield (id, description, mutated source, expectation) ; expectation = ('reject', decl) | ('accept',)"""
    secs = sections(data)
    code = [s for s in secs if s[0] == 10][0]
    d = bytearray(data); d[(code[2] + code[3]) // 2] ^= 0x04
    yield ('code-bit-flip', 'one bit flipped inside the code section of `bytes`', with_bytes(src, bytes(d)), ('reject', {'decode_eq'}))

    def value(rhs):
        m = re.search(r'\b(\d+)#(32|64)\b', rhs)
        return rhs[:m.start()] + '%d#%s' % (int(m.group(1)) + 1, m.group(2)) + rhs[m.end():] if m else None
    s2, nm = mutate_theorem(src, value, 'eq')
    yield ('wrong-value', 'a constant changed in one node equation', s2, ('reject', {nm}))

    def arg(rhs):
        for a, b in (('l0', 'l1'), ('a0', 'a1'), ('l1', 'l2')):
            if re.search(r'\b%s\b' % a, rhs) and re.search(r'\b%s\b' % b, rhs):
                return re.sub(r'\b%s\b' % a, b, rhs, count=1)
        return None
    s3, nm = mutate_theorem(src, arg, 'eq')
    yield ('wrong-argument', 'a variable replaced by another one in one node equation', s3, ('reject', {nm}))

    def leaf(rhs):
        return rhs.replace('.trap', '.oof', 1) if '.trap' in rhs else None
    s4, nm = mutate_theorem(src, leaf, 'eq')
    yield ('wrong-outcome', 'a `.trap` leaf replaced by `.oof` in one node equation', s4, ('reject', {nm}))

    # --- campaign 2, workstream C: segment lemmas and node equations as their instances
    def eqs_of(seg):
        return {n for n, _, _ in theorems(src, 'eq') if n.rsplit('.', 1)[0] == seg.rsplit('.', 1)[0]}
    s6, nm = mutate_theorem(src, value, 'seg')
    yield ('wrong-segment-value', 'a constant changed in one segment lemma (its node equation must fall with it)',
           s6, ('reject', {nm} | eqs_of(nm)) if nm else ('reject', None))
    s7, nm = mutate_theorem(src, lambda rhs: rhs.replace('(k .trap)', '(k .oof)', 1) if '(k .trap)' in rhs else None, 'seg')
    yield ('wrong-segment-leaf', 'a segment lemma hands `.oof` instead of `.trap` to its continuation',
           s7, ('reject', {nm} | eqs_of(nm)) if nm else ('reject', None))

    def jump(rhs):
        m = re.search(r'\bf(\d+)\.n(\d+) host', rhs)
        if not m:
            return None
        other = '1' if m.group(2) != '1' else '0'
        return rhs[:m.start(2)] + other + rhs[m.end(2):]
    s8, nm = mutate_theorem(src, jump, 'eq')
    yield ('wrong-jump', 'a node equation jumps to another node of the same function', s8, ('reject', {nm}))

    def hole(proof):
        m = re.search(r'\.seg host fuel (\S+) (f\d+\.c\d+\w*) (f\d+\.c\d+\w*)', proof)
        if not m or m.group(2) == m.group(3):
            return None
        return proof[:m.start(2)] + m.group(3) + ' ' + m.group(2) + proof[m.end(3):]
    s9, nm = mutate_proof(src, hole)
    yield ('wrong-instance-code', 'a node equation instantiates its segment lemma with the wrong code', s9, ('reject', {nm}))

    def cont(proof):
        m = re.search(r'\.seg host fuel \((f\d+\.K)(\d+) ', proof)
        if not m:
            return None
        return proof[:m.start(2)] + str(int(m.group(2)) + 1) + proof[m.end(2):]
    s10, nm = mutate_proof(src, cont)
    yield ('wrong-instance-continuation', 'a node equation instantiates its segment lemma with the wrong continuation',
           s10, ('reject', {nm}))

    cust = [s for s in secs if s[0] == 0]
    if cust:
        c = cust[-1]
        d = bytearray(data); d[c[3] - 1] ^= 0x01          # last payload byte, after the name
        yield ('custom-payload-bit-flip', 'one bit flipped in the payload of a custom section (documented: not pinned)',
               with_bytes(src, bytes(d)), ('accept',))
    # --- campaign 2, workstream A: the decoder is strict about malformed binaries
    ty = [s for s in secs if s[0] == 1][0]
    yield ('duplicate-section', 'a second copy of the type section appended to `bytes`',
           with_bytes(src, data + data[ty[1]:ty[3]]), ('reject', {'decode_eq'}))
    size = data[ty[1] + 1]
    if size < 0x80:
        d = data[:ty[1] + 1] + bytes([size | 0x80, 0x80, 0x80, 0x80, 0x10]) + data[ty[1] + 2:]
        yield ('leb-unused-bits', 'a section size re-encoded in 5 bytes with a set bit beyond 32 bits',
               with_bytes(src, d), ('reject', {'decode_eq'}))
        d = data[:ty[1] + 1] + bytes([size | 0x80, 0x80, 0x80, 0x80, 0x00]) + data[ty[1] + 2:]
        yield ('leb-padded', 'a section size re-encoded in 5 bytes, same value (the format allows it)',
               with_bytes(src, d), ('accept',))
    m = re.search(r'^(def f\d+\.g\d+[^\n]*? : Instrs := .*?)\.localGet (\d+)', src, re.M)
    if m:
        s5 = src[:m.start(2)] + str(int(m.group(2)) + 1) + src[m.end(2):]
        yield ('wrong-code-literal', 'an instruction of the module literal changed', s5, ('reject', None))


STRESS = {
    'fib-unrolled-40': lambda: '(module (func (export "f") (param i32 i32) (result i32) (local i32)\n' +
    '  local.get 0 local.get 1 i32.add local.set 2 local.get 1 local.set 0 local.get 2 local.set 1\n' * 40 +
    '  local.get 1))\n',
    'br_if-on-x-minus-1': lambda: '(module (func (export "f") (param i32) (result i32) (local i32)\n'
    '  (loop\n    local.get 1 i32.const 1 i32.add local.set 1\n'
    '    local.get 0 i32.const -1 i32.add local.tee 0\n    br_if 0)\n  local.get 1))\n',
    'i64-br_if-on-x-minus-1': lambda: '(module (func (export "f") (param i64) (result i64) (local i64)\n'
    '  (loop\n    local.get 1 i64.const 1 i64.add local.set 1\n'
    '    local.get 0 i64.const -1 i64.add local.tee 0\n    i64.const 0 i64.ne\n    br_if 0)\n  local.get 1))\n',
    'diamonds-30': lambda: '(module (func (export "f") (param i32 i32) (result i32)\n' +
    '  (if (i32.and (local.get 0) (i32.const 1)) (then (local.set 1 (i32.add (local.get 1) (i32.const 3))))'
    ' (else (local.set 1 (i32.mul (local.get 1) (i32.const 5)))))\n  (local.set 0 (i32.shr_u (local.get 0) (i32.const 1)))\n' * 30 +
    '  local.get 1))\n',
}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--name', default='controls-' + time.strftime('%Y%m%d-%H%M%S'))
    ap.add_argument('--only', default=None)
    ap.add_argument('--wasm', default=os.path.join(ROOT, 'build', 'c', 'gcd_lcm__clang-O2.wasm'))
    a = ap.parse_args()
    os.makedirs(CTL, exist_ok=True)
    rows = []
    ok_all = True
    data = open(a.wasm, 'rb').read()
    ml = ModuleLifter(data, 'Ctl')
    src = ml.lift()
    out, t, bad, to = lean(src, 'Ctl')
    base_ok = not bad and not to and audit_clean(out)
    rows.append({'id': 'unmodified', 'kind': 'control', 'expected': 'accept', 'observed': 'accept' if base_ok else 'reject %s' % sorted(map(str, bad)), 'ok': base_ok, 'seconds': round(t, 1)})
    for cid, desc, msrc, exp in controls(src, data, 'Ctl'):
        if a.only and not re.search(a.only, cid):
            continue
        if msrc is None:
            rows.append({'id': cid, 'kind': 'control', 'description': desc, 'ok': False, 'observed': 'mutation did not apply'})
            continue
        out, t, bad, to = lean(msrc, 'Ctl_' + re.sub(r'\W', '_', cid))
        if exp[0] == 'accept':
            ok = not bad and not to and audit_clean(out)
            obs = 'accept' if ok else 'reject %s' % sorted(map(str, bad))
        else:
            ok = (not to) and bool(bad) and (exp[1] is None or bad == exp[1])
            obs = 'reject %s' % sorted(map(str, bad)) if bad else ('timeout' if to else 'accept')
        rows.append({'id': cid, 'kind': 'control', 'description': desc,
                     'expected': exp[0] + (' ' + str(sorted(map(str, exp[1]))) if len(exp) > 1 and exp[1] else ''), 'observed': obs,
                     'ok': ok, 'seconds': round(t, 1)})
    for sid, gen in STRESS.items():
        if a.only and not re.search(a.only, sid):
            continue
        wat = os.path.join(CTL, sid + '.wat')
        wasm = os.path.join(CTL, sid + '.wasm')
        open(wat, 'w').write(gen())
        p = subprocess.run(['node', os.path.join(ROOT, 'wat2wasm.js'), os.path.join(TOP, 'tools', 'node_modules', 'wabt'), wat, wasm],
                           capture_output=True, text=True)
        if p.returncode != 0:
            rows.append({'id': sid, 'kind': 'stress', 'ok': False, 'observed': 'wat2wasm: ' + p.stderr[:100]})
            continue
        ns = 'Stress_' + re.sub(r'\W', '_', sid)
        ml = ModuleLifter(open(wasm, 'rb').read(), ns)
        s = ml.lift()
        partial = any(f['partial'] for f in ml.report['functions'].values()) or ml.report['skipped']
        out, t, bad, to = lean(s, ns, timeout=STRESS_LIMIT)
        ok = not bad and not to and not partial and audit_clean(out)
        rows.append({'id': sid, 'kind': 'stress', 'expected': 'certified within %d s' % STRESS_LIMIT,
                     'observed': 'timeout' if to else ('certified' if ok else 'rejected %s' % sorted(map(str, bad))),
                     'ok': ok, 'seconds': round(t, 1), 'equations': ml.report['equations']})
    outdir = os.path.join(ROOT, 'results', a.name)
    os.makedirs(outdir, exist_ok=True)
    json.dump(rows, open(os.path.join(outdir, 'controls.json'), 'w'), indent=1)
    for r in rows:
        ok_all = ok_all and r['ok']
        print('%-4s %-8s %-28s expected: %-44s observed: %-44s %ss' % (
            'ok' if r['ok'] else 'BAD', r['kind'], r['id'], r.get('expected', '')[:44], r.get('observed', '')[:44], r.get('seconds', '')))
    print('controls and stress cases: %s' % ('all as expected' if ok_all else 'UNEXPECTED BEHAVIOUR'))
    sys.exit(0 if ok_all else 1)


if __name__ == '__main__':
    main()
