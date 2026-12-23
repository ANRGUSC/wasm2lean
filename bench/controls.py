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
from wasm2lean import lift as LIFT                      # noqa: E402
from wasm2lean.lift import ModuleLifter                 # noqa: E402
from wasm2lean import wasmparse, check                  # noqa: E402
import run as R                                         # noqa: E402

CTL = os.path.join(ROOT, 'build', 'controls')
STRESS_LIMIT = 120
SIZES = ('LEAF_BYTES', 'RUN_INSTRS', 'GROUP_ITEMS', 'GROUP_BYTES', 'FUNC_GROUP')


def lean(src, ns, timeout=600):
    """-> (output, seconds, set of declarations with an error, timed_out)"""
    os.makedirs(R.GEN, exist_ok=True)
    path = os.path.join(R.GEN, ns + '.lean')
    open(path, 'w').write(src)
    r = check.run_lean([path], R.LEAN_DIR, check.LIB, timeout)
    bad = set(check.decl_errors(src, r['out']))
    if r['rc'] != 0 and not bad and not r['timed_out']:
        bad.add(None)
    return r['out'], r['wall'], bad, r['timed_out']


def audit_clean(out):
    m = check.AUDIT_RE.search(out)
    if not m:
        return False
    axs = set(a.strip() for a in (m.group(2) + ',' + m.group(3)).split(',') if a.strip())
    return axs <= R.STD_AXIOMS


def lift_with(data, ns, **sizes):
    """lift with other leaf and group sizes (tiny ones force the composed decode facts)"""
    old = {k: getattr(LIFT, k) for k in SIZES}
    try:
        for k, v in sizes.items():
            setattr(LIFT, k, v)
        return ModuleLifter(data, ns).lift()
    finally:
        for k, v in old.items():
            setattr(LIFT, k, v)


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


BLOB_RE = re.compile(r'^/-! ### the file: .*?^def bytes : List Nat := file\.bytes\n', re.M | re.S)


def with_bytes(src, data):
    """the lifted file over another file literal (module literal, decode facts and
    equations unchanged)"""
    assert BLOB_RE.search(src)
    return BLOB_RE.sub(lambda _: '\n'.join(LIFT.blob_lines(data)), src, count=1)


def decode_claim(data, ns, claim):
    """a file with only the file literal and one claim about `decode file.bytes`, decided by
    kernel evaluation of the whole decoder (small files only)"""
    return '\n'.join(['import Wasm2Lean', 'open Wasm2Lean', 'set_option maxRecDepth 1000000', 'namespace %s' % ns]
                     + LIFT.blob_lines(data) + ['theorem claim : %s := by kernel_rfl' % claim, 'end %s' % ns,
                                               '#w2l_audit %s' % ns]) + '\n'


def sub_first(src, pattern, repl):
    """replace the first match of `pattern` (a function of the match gives the new text);
    returns (new source, name of the declaration it is in) or (None, None)"""
    m = re.search(pattern, src, re.M)
    if not m:
        return None, None
    name = None
    for d in re.finditer(r'^(?:theorem|def|defnode)\s+([\w.]+)', src[:m.end()], re.M):
        name = d.group(1)
    return src[:m.start()] + repl(m) + src[m.end():], name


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
    """yield (id, description, mutated source, expectation); expectation =
    ('reject', decls) exactly these | ('reject', None) anything | ('accept',) |
    ('reject-incl', decls) at least these, where 'decode_eq' means: the audit reports that
    the decode certificate depends on a rejected declaration"""
    secs = sections(data)
    code = [s for s in secs if s[0] == 10][0]
    d = bytearray(data); d[(code[2] + code[3]) // 2] ^= 0x04
    yield ('code-bit-flip', 'one bit flipped inside the code section of the file literal', with_bytes(src, bytes(d)),
           ('reject-incl', {'decode_eq'}))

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
        return re.sub(r'\(\.trap ⟨[^⟩]*⟩\)', '.oof', rhs, count=1) if re.search(r'\(\.trap ⟨[^⟩]*⟩\)', rhs) else None
    s4, nm = mutate_theorem(src, leaf, 'eq')
    yield ('wrong-outcome', 'a `.trap` leaf replaced by `.oof` in one node equation', s4, ('reject', {nm}))

    # --- campaign 2, workstream C: segment lemmas and node equations as their instances
    def eqs_of(seg):
        return {n for n, _, _ in theorems(src, 'eq') if n.rsplit('.', 1)[0] == seg.rsplit('.', 1)[0]}
    s6, nm = mutate_theorem(src, value, 'seg')
    yield ('wrong-segment-value', 'a constant changed in one segment lemma (its node equation must fall with it)',
           s6, ('reject', {nm} | eqs_of(nm)) if nm else ('reject', None))
    s7, nm = mutate_theorem(src, lambda rhs: re.sub(r'\(k \(\.trap ⟨[^⟩]*⟩\)\)', '(k .oof)', rhs, count=1)
                            if re.search(r'\(k \(\.trap ⟨[^⟩]*⟩\)\)', rhs) else None, 'seg')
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
    dup = data + data[ty[1]:ty[3]]
    yield ('duplicate-section', 'a second copy of the type section appended to the file literal',
           with_bytes(src, dup), ('reject-incl', {'decode_eq'}))
    yield ('duplicate-section-none', 'for that file `decode file.bytes = none` holds (kernel evaluation of the decoder)',
           decode_claim(dup, ns + '_dup', 'decode file.bytes = none'), ('accept',))
    size = data[ty[1] + 1]
    if size < 0x80:
        d = data[:ty[1] + 1] + bytes([size | 0x80, 0x80, 0x80, 0x80, 0x10]) + data[ty[1] + 2:]
        yield ('leb-unused-bits', 'a section size re-encoded in 5 bytes with a set bit beyond 32 bits: `decode file.bytes = none`',
               decode_claim(d, ns + '_leb', 'decode file.bytes = none'), ('accept',))
        yield ('leb-unused-bits-some', '... and the claim that it decodes to something is rejected',
               decode_claim(d, ns + '_leb2', '(decode file.bytes).isSome = true'), ('reject', {'claim'}))
        d = data[:ty[1] + 1] + bytes([size | 0x80, 0x80, 0x80, 0x80, 0x00]) + data[ty[1] + 2:]
        yield ('leb-padded', 'a section size re-encoded in 5 bytes, same value (the format allows it): lifted again',
               ModuleLifter(d, ns).lift(), ('accept',))
    m = re.search(r'^(def f\d+\.g\d+[^\n]*? : Instrs := .*?)\.localGet (\d+)', src, re.M)
    if m:
        s5 = src[:m.start(2)] + str(int(m.group(2)) + 1) + src[m.end(2):]
        yield ('wrong-code-literal', 'an instruction of the module literal changed', s5, ('reject', None))
    # --- campaign 2, workstream C: decode facts about byte ranges of the file literal
    s11, nm = sub_first(src, r'^theorem f\d+\.code : Decode\.Reads file \(Decode\.code \w+\) (\d+) (\d+) ',
                        lambda m: m.group(0)[:m.start(2) - m.start()] + str(int(m.group(2)) - 1) + ' ')
    yield ('wrong-range', 'the byte range of one function shortened by one byte', s11, ('reject-incl', {nm, 'decode_eq'}))
    s12, nm = sub_first(src, r'Decode\.Reads file Decode\.secHdr (\d+) (\d+) \((\d+), (\d+)\)',
                        lambda m: m.group(0)[:m.start(4) - m.start()] + str(int(m.group(4)) + 1) + ')')
    yield ('wrong-section-size', 'the size of one section misstated', s12, ('reject-incl', {nm, 'decode_eq'}))
    s13, nm = sub_first(src, r'^def file : Decode\.File := ⟨blob\.root, (\d+), (\d+)⟩',
                        lambda m: m.group(0)[:m.start(2) - m.start()] + str(int(m.group(2)) + 1) + '⟩')
    yield ('wrong-file-length', 'the length of the file overstated by one', s13, ('reject-incl', {'decode_eq'}))
    s14, nm = sub_first(src, r'^def blob\.root : Decode\.Blob :=\n(?:.*\n)*?.*\(\.leaf 0x([0-9a-f]+)\)',
                        lambda m: m.group(0)[:-3] + ('0' if m.group(0)[-3] != '0' else '1') + m.group(0)[-2:])
    yield ('wrong-file-block', 'one hex digit of the file literal changed', s14, ('reject-incl', {'decode_eq'}))


def composed_controls(data, ns):
    """the same module lifted with tiny leaves, so that every decode fact is composed"""
    src = lift_with(data, ns, LEAF_BYTES=16, RUN_INSTRS=4, GROUP_ITEMS=2, GROUP_BYTES=16, FUNC_GROUP=2)
    yield ('composed-unmodified', 'tiny leaves: every decode fact is composed by lemmas', src, ('accept',))
    s1, nm = sub_first(src, r'^theorem f\d+\.p\d+\w* : Decode\.Parses file \w+ (\d+) (\d+) (\d+) .* := by kernel_exact',
                       lambda m: m.group(0)[:m.start(1) - m.start()] + str(int(m.group(1)) - 1) + m.group(0)[m.end(1) - m.start():])
    yield ('composed-wrong-fuel', 'the fuel bound of a composed fact understated', s1, ('reject-incl', {nm, 'decode_eq'}))
    s2, nm = sub_first(src, r'^theorem f\d+\.q\d+ : Decode\.Reads file \(Decode\.items \w+ \d+ \d+\) \d+ \d+ \[[^\]]*?\.localGet (\d+)',
                       lambda m: m.group(0)[:m.start(1) - m.start()] + str(int(m.group(1)) + 1))
    yield ('composed-wrong-instruction', 'an instruction misstated in a leaf fact', s2, ('reject-incl', {nm, 'decode_eq'}))
    s3, nm = sub_first(src, r'^theorem f\d+\.q\d+ : Decode\.Reads file \(Decode\.itemsHdr \w+ \d+ \d+\) (\d+) (\d+) ',
                       lambda m: m.group(0)[:m.start(2) - m.start()] + str(int(m.group(2)) + 1) + ' ')
    yield ('composed-wrong-split', 'the end of a leaf range moved by one byte', s3, ('reject-incl', {nm, 'decode_eq'}))
    s4, nm = sub_first(src, r'^theorem sec\d+\.g\d+ : Decode\.Reads file \(Decode\.vecN [\w.«»() ]+? (\d+)\) (\d+) (\d+) ',
                       lambda m: m.group(0)[:m.start(1) - m.start()] + str(int(m.group(1)) + 1) + m.group(0)[m.end(1) - m.start():])
    yield ('composed-wrong-count', 'the number of items of a vector group overstated', s4, ('reject-incl', {nm, 'decode_eq'}))


def data_controls(data, ns):
    """a module with a data segment: its bytes are a range of the file"""
    src = ModuleLifter(data, ns).lift()
    yield ('data-unmodified', 'module with a data segment', src, ('accept',))
    s1, nm = sub_first(src, r'file\.slx (\d+) (\d+) \[\]',
                       lambda m: 'file.slx %d %s []' % (int(m.group(1)) + 1, m.group(2)))
    yield ('wrong-data-range', 'the byte range of a data segment misstated in the module literal', s1,
           ('reject-incl', {'decode_eq'}))
    src2 = lift_with(data, ns, LEAF_BYTES=16, GROUP_BYTES=16, GROUP_ITEMS=2)
    yield ('data-composed-unmodified', 'the data segment as a composed fact (header read, bytes not unpacked)', src2, ('accept',))
    s2, nm = sub_first(src2, r'Decode\.Reads file Decode\.dataHdr \d+ \d+ \(.*?, (\d+)\)\) krfl',
                       lambda m: m.group(0)[:m.start(1) - m.start()] + str(int(m.group(1)) - 1) + m.group(0)[m.end(1) - m.start():])
    yield ('data-wrong-length', 'the length of a data segment misstated in its header fact', s2, ('reject-incl', {nm, 'decode_eq'}))


def frame_controls(data, hdata, ns):
    """the frame analysis: the effects claimed by the (untrusted) lifter are checked per function"""
    def lift(d, tamper=None):
        ml = ModuleLifter(d, ns)
        ml.frame_tamper = tamper
        return ml.lift(), ml

    def set_eff(f, e):
        def t(eff, tsup):
            eff = list(eff)
            eff[f] = e
            return eff, tsup
        return t
    BOT = (False, False, False, 0, 0)
    src, ml = lift(data)
    yield ('frame-unmodified', 'module with stores, global writes, calls and an indirect call: frame contracts accepted',
           src, ('accept',))
    effs = {int(k): tuple(v) for k, v in ml.frame_report['effects'].items()}
    w = min(f for f, e in effs.items() if e[1])
    g = min(f for f, e in effs.items() if e[3])
    yield ('frame-write-claimed-pure', 'a function that writes memory claimed to change nothing',
           lift(data, set_eff(w, BOT))[0], ('reject-incl', {'f%d.frame_ok' % w, 'decode_eq'}))
    e = effs[g]
    yield ('frame-global-dropped', 'a global that a function sets removed from its effect',
           lift(data, set_eff(g, (False, e[1], e[2], 0, e[4])))[0], ('reject-incl', {'f%d.frame_ok' % g, 'decode_eq'}))
    yield ('frame-table-too-small', 'the effect of the function table claimed to be empty',
           lift(data, lambda eff, tsup: (eff, BOT))[0], ('reject-incl', {'frame.table', 'decode_eq'}))
    s2, nm = sub_first(src, r'^theorem frame\.count : Frame\.countFramed effs \d+ = (\d+)',
                       lambda m: m.group(0)[:m.start(1) - m.start()] + str(int(m.group(1)) + 1))
    yield ('frame-count-overstated', 'the number of functions with a frame contract overstated by one',
           s2, ('reject-incl', {'frame.count', 'decode_eq'}))
    s3, nm = sub_first(src, r'^theorem f%d\.frame_ok : Frame\.checkFn effs tsup \(effs (\d+)\)' % w,
                       lambda m: m.group(0)[:m.start(1) - m.start()] + '999999)')
    yield ('frame-wrong-index', 'a body checked against the effect of another index (one past the last function: no effect)',
           s3, ('reject-incl', {'f%d.frame_ok' % w, 'decode_eq'}))
    hsrc, hml = lift(hdata)
    yield ('frame-host-unmodified', 'module with an import: the import and its callers have effect `top`', hsrc, ('accept',))
    yield ('frame-import-claimed-pure', 'an imported function claimed to change nothing',
           lift(hdata, set_eff(0, BOT))[0], ('reject-incl', {'frame.imports', 'decode_eq'}))
    caller = min(int(k) for k, v in hml.frame_report['effects'].items() if v[0])
    yield ('frame-import-caller-claimed-pure', 'a function that calls an import claimed to change nothing',
           lift(hdata, set_eff(caller, BOT))[0], ('reject-incl', {'f%d.frame_ok' % caller, 'decode_eq'}))
    # the set of imports a function may call (campaign 2, workstream F)
    ce = tuple(hml.frame_report['effects'][str(caller)])
    low = ce[4] & -ce[4]
    yield ('frame-import-missing-from-mask', 'an import that a function calls left out of the set of imports it may call',
           lift(hdata, set_eff(caller, ce[:4] + (ce[4] & ~low,)))[0], ('reject-incl', {'f%d.frame_ok' % caller, 'decode_eq'}))
    yield ('frame-import-wrong-bit', 'import 0 claimed to be a call of import 1',
           lift(hdata, set_eff(0, (True, False, False, 0, 2)))[0], ('reject-incl', {'frame.imports', 'decode_eq'}))


# host calls: the world (host state and trace) that a call leaves, traps and exits
HOST_CTL = '''(module
  (import "env" "log" (func $log (param i32) (result i32)))
  (import "env" "tick" (func $tick))
  (memory 1)
  (func (export "after") (param i32) (result i32)
    (i32.load (call $log (local.get 0))))
  (func (export "twice") (param i32) (result i32)
    call $tick
    (i32.div_u (i32.const 100) (call $log (local.get 0)))))
'''


def host_controls(ns):
    """host calls: a lifter that loses a call from the trace, reports a trap in the wrong
    world, or turns an exit of the callee into a trap must be rejected"""
    wat = os.path.join(CTL, 'host-ctl.wat')
    wasm = os.path.join(CTL, 'host-ctl.wasm')
    open(wat, 'w').write(HOST_CTL)
    subprocess.run(['node', os.path.join(ROOT, 'wat2wasm.js'), os.path.join(TOP, 'tools', 'node_modules', 'wabt'), wat, wasm],
                   check=True, capture_output=True)
    src = ModuleLifter(open(wasm, 'rb').read(), ns).lift()
    yield ('host-unmodified', 'module that calls imports, then loads, divides', src, ('accept',))
    for cid, desc, pat, fn in (
            ('host-trap-in-old-world', 'a trap after a host call reported with the world before the call',
             r'\(fun x\d+ => [^\n]*?\) \(\.trap ⟨mem\d*, \[\], (w\d+)⟩\)\) \(fun st => \.trap st\)',
             lambda m: m.group(0)[:m.start(1) - m.start()] + 'w' + m.group(0)[m.end(1) - m.start():]),
            ('host-call-not-in-trace', 'the code after a host call continues in the world before the call',
             r'\.ok \[\.i32 x\d+\] ⟨mem\d+, \[\], (w\d+)⟩',
             lambda m: m.group(0)[:m.start(1) - m.start()] + 'w' + m.group(0)[m.end(1) - m.start():]),
            ('host-exit-as-trap', 'an exit of the callee turned into a trap',
             r'\(fun x st => \.exit x st\)', lambda m: '(fun x st => .trap st)'),
            ('host-wrong-import', 'a call of import 0 summarised as a call of import 1 (same arguments)',
             r'hostCall host 0 ', lambda m: 'hostCall host 1 '),
            ('host-trap-swallowed', 'a trap of the callee turned into a normal return',
             r'\(fun st => \.trap st\)', lambda m: '(fun st => .ok [.i32 0#32] st)')):
        s1, nm = sub_first(src, pat, fn)
        yield (cid, desc, s1, ('reject-incl', {nm}))



# the store of a trap: what a program wrote before it trapped is not rolled back
TRAP_CTL = '''(module
  (import "env" "poke" (func $poke (param i32) (result i32)))
  (memory 1)
  (global $g (mut i32) (i32.const 0))
  (func $inner (param i32)
    (i32.store (i32.const 0) (local.get 0))
    (global.set $g (i32.const 9))
    unreachable)
  (func (export "fail") (param i32) (call $inner (local.get 0)) (global.set $g (i32.const 42)))
  (func (export "div") (param i32 i32) (result i32)
    (i32.store (i32.const 8) (local.get 0))
    (global.set $g (local.get 1))
    (i32.div_u (local.get 0) (local.get 1)))
  (func (export "hostthen") (param i32) (result i32)
    (i32.store (i32.const 16) (local.get 0))
    (global.set $g (i32.const 5))
    (i32.load (call $poke (local.get 0))))
  (func (export "read") (result i32 i32)
    (i32.load (i32.const 0)) (global.get $g)))
'''


def trap_controls(ns):
    """the store of a trap: a lifter that rolls a write or a global back at a trap, drops
    what a callee or the host wrote before it trapped, or lets the caller run on after a
    callee's trap must be rejected"""
    wat = os.path.join(CTL, 'trap-ctl.wat')
    wasm = os.path.join(CTL, 'trap-ctl.wasm')
    open(wat, 'w').write(TRAP_CTL)
    subprocess.run(['node', os.path.join(ROOT, 'wat2wasm.js'), os.path.join(TOP, 'tools', 'node_modules', 'wabt'), wat, wasm],
                   check=True, capture_output=True)
    src = ModuleLifter(open(wasm, 'rb').read(), ns).lift()
    yield ('trap-unmodified', 'module whose functions write memory and a global and then trap, '
           'directly, in a callee and after a host call', src, ('accept',))
    for cid, desc, pat, fn in (
            ('trap-memory-rolled-back', 'the store of a trap reported with the memory before the write',
             r'\(fun mem1 => \(\.trap ⟨(mem1), \[\.i32 9#32\], w⟩\)\)',
             lambda m: m.group(0).replace('⟨mem1,', '⟨mem,')),
            ('trap-global-rolled-back', 'the store of a trap reported with the global before the assignment',
             r'\(fun mem1 => \(\.trap ⟨mem1, \[\.i32 (9#32)\], w⟩\)\)',
             lambda m: m.group(0).replace('[.i32 9#32]', '[.i32 g0]')),
            ('trap-callee-store-dropped', 'a trap of the callee reported with the store of the caller before the call',
             r'\(fun \(r1 : Unit\)[^\n]*?\) \(fun st => \.trap st\)',
             lambda m: m.group(0).replace('(fun st => .trap st)', '(fun st => .trap ⟨mem, [.i32 g0], w⟩)')),
            ('trap-caller-runs-on', 'after a trap of the callee the next instruction of the caller is reported as executed',
             r'\(fun \(r1 : Unit\)[^\n]*?\) \(fun st => \.trap st\)',
             lambda m: m.group(0).replace('(fun st => .trap st)', '(fun st => .trap ⟨st.mem, [.i32 42#32], st.world⟩)')),
            ('trap-division-store-early', 'a division trap reported with the store before the preceding write',
             r'bif I32\.isZero l1 then \(\.trap ⟨mem1, \[\.i32 l1\], w⟩\)',
             lambda m: 'bif I32.isZero l1 then (.trap ⟨mem, [.i32 g0], w⟩)'),
            ('trap-host-store-dropped', 'a trap of an imported function reported with the store before the call '
             '(what the host wrote and its trace entry lost)',
             r'\(\.trap ⟨mem3, \[\.i32 gs4\.1\], w5⟩\)\) \(fun st => \.trap st\)',
             lambda m: m.group(0).replace('(fun st => .trap st)', '(fun st => .trap ⟨mem1, [.i32 5#32], w⟩)')),
            ('trap-exit-store-dropped', 'an exit of an imported function reported with the store before the call',
             r'\(fun x st => \.exit x st\) \.oof \.invalid \.unsupported\) \(\.trap ⟨mem, \[\.i32 g0\], w⟩\)',
             lambda m: m.group(0).replace('(fun x st => .exit x st)', '(fun x st => .exit x ⟨mem1, [.i32 5#32], w⟩)'))):
        s1, nm = sub_first(src, pat, fn)
        yield (cid, desc, s1, ('reject-incl', {nm}))


# WASI: frame contracts under the interface contract of the standard
WASI_CTL = '''(module
  (import "wasi_snapshot_preview1" "fd_write" (func $fd_write (param i32 i32 i32 i32) (result i32)))
  (import "wasi_snapshot_preview1" "fd_close" (func $fd_close (param i32) (result i32)))
  (import "env" "log" (func $log (param i32)))
  (memory (export "memory") 1)
  (global $n (mut i32) (i32.const 0))
  (func (export "say") (param i32) (result i32)
    (i32.store (i32.const 0) (i32.const 16))
    (i32.store (i32.const 4) (local.get 0))
    (call $fd_write (i32.const 1) (i32.const 0) (i32.const 1) (i32.const 8)))
  (func (export "shut") (param i32) (result i32)
    (global.set $n (i32.add (global.get $n) (i32.const 1)))
    (call $fd_close (local.get 0)))
  (func (export "note") (param i32) (call $log (local.get 0))))
'''


def wasi_controls(ns):
    """WASI: the effects assumed for the functions of the standard are checked against the
    interface contract (`Wasi.importsOK`), and an import outside the standard gets none"""
    wat = os.path.join(CTL, 'wasi-ctl.wat')
    wasm = os.path.join(CTL, 'wasi-ctl.wasm')
    open(wat, 'w').write(WASI_CTL)
    subprocess.run(['node', os.path.join(ROOT, 'wat2wasm.js'), os.path.join(TOP, 'tools', 'node_modules', 'wabt'), wat, wasm],
                   check=True, capture_output=True)
    data = open(wasm, 'rb').read()

    def lift(tamper=None):
        ml = ModuleLifter(data, ns)
        ml.wasi_tamper = tamper
        return ml.lift(), ml

    def set_eff(f, e):
        def t(eff, tsup):
            eff = list(eff)
            eff[f] = e
            return eff, tsup
        return t
    src, ml = lift()
    we = {int(k): tuple(v) for k, v in ml.frame_report['wasi']['effects'].items()}
    # imports 0 fd_write, 1 fd_close, 2 env.log; functions 3 say, 4 shut, 5 note
    assert not we[3][0] and not we[4][0] and we[5][0], we
    yield ('wasi-unmodified', 'module that calls fd_write, fd_close and an import outside the standard: '
           'the callers of the first two get a frame contract, the caller of the third none', src, ('accept',))
    yield ('wasi-writing-import-claimed-silent', 'fd_write (returns through memory) given the effect "no memory write"',
           lift(set_eff(0, (False, False, False, 0, 1)))[0], ('reject-incl', {'wasi.imports'}))
    yield ('wasi-unknown-import-given-contract', 'an import outside the standard given the effect of a function of the standard',
           lift(set_eff(2, (False, False, False, 0, 4)))[0], ('reject-incl', {'wasi.imports'}))
    yield ('wasi-import-wrong-bit', 'fd_close claimed to be a call of import 0',
           lift(set_eff(1, (False, False, False, 0, 1)))[0], ('reject-incl', {'wasi.imports'}))
    yield ('wasi-caller-claimed-silent', 'a function that calls fd_write claimed not to write memory',
           lift(set_eff(3, (False, False, False, 0, 1)))[0], ('reject-incl', {'f3.wasi_ok'}))
    yield ('wasi-global-dropped', 'the global a caller of fd_close sets removed from its effect',
           lift(set_eff(4, (False, False, False, 0, 2)))[0], ('reject-incl', {'f4.wasi_ok'}))
    s2, nm = sub_first(src, r'^theorem wasi\.count : Frame\.countFramed wasi\.effs \d+ = (\d+)',
                       lambda m: m.group(0)[:m.start(1) - m.start()] + str(int(m.group(1)) + 1))
    yield ('wasi-count-overstated', 'the number of functions with a frame contract under the WASI contract overstated by one',
           s2, ('reject-incl', {'wasi.count'}))


# float instructions: arithmetic, comparison, trapping and saturating truncation, conversions
FLOAT_CTL = '''(module
  (func (export "sub") (param f64 f64) (result f64) (f64.sub (local.get 0) (local.get 1)))
  (func (export "lt") (param f64 f64) (result i32) (f64.lt (local.get 0) (local.get 1)))
  (func (export "to_int") (param f64) (result i32) (i32.trunc_f64_s (local.get 0)))
  (func (export "sat") (param f32) (result i64) (i64.trunc_sat_f32_u (local.get 0)))
  (func (export "conv") (param i64) (result f32) (f32.convert_i64_u (local.get 0)))
  (func (export "mix") (param f32 f64) (result f32)
    (f32.sqrt (f32.add (local.get 0) (f32.demote_f64 (local.get 1))))))
'''


def float_controls(ns):
    """float instructions: a lifter that misstates the operation, the operand order, the
    signedness, the trap or the NaN choice must be rejected"""
    wat = os.path.join(CTL, 'float-ctl.wat')
    wasm = os.path.join(CTL, 'float-ctl.wasm')
    open(wat, 'w').write(FLOAT_CTL)
    subprocess.run(['node', os.path.join(ROOT, 'wat2wasm.js'), os.path.join(TOP, 'tools', 'node_modules', 'wabt'), wat, wasm],
                   check=True, capture_output=True)
    src = ModuleLifter(open(wasm, 'rb').read(), ns).lift()
    yield ('float-unmodified', 'module of float instructions', src, ('accept',))
    for cid, desc, pat, repl in (
            ('float-wrong-operation', 'f64.sub summarised as an addition',
             r'F64\.binop host\.nan \.sub', 'F64.binop host.nan .add'),
            ('float-swapped-operands', 'the operands of f64.sub exchanged',
             r'F64\.binop host\.nan \.sub l0 l1', 'F64.binop host.nan .sub l1 l0'),
            ('float-wrong-comparison', 'f64.lt summarised as f64.le',
             r'F64\.rel \.lt', 'F64.rel .le'),
            ('float-wrong-signedness', 'i32.trunc_f64_s summarised as the unsigned truncation',
             r'F64\.toI32 true', 'F64.toI32 false'),
            ('float-trap-dropped', 'the trap of i32.trunc_f64_s replaced by a result',
             r'optK \(F64\.toI32 true l0\) \(fun x\d+ => ([^\n]*?)\) \(\.trap ⟨mem, \[\], w⟩\) := by',
             None),
            ('float-saturating-as-trapping-width', 'i64.trunc_sat_f32_u summarised with the wrong source width',
             r'F32\.toI64Sat false l0', 'F32.toI64Sat false (BitVec.setWidth 32 (F64.promote host.nan l0))'),
            ('float-wrong-conversion', 'f32.convert_i64_u summarised as the signed conversion',
             r'F32\.ofI64 false', 'F32.ofI64 true'),
            ('float-nan-fixed', 'the NaN choice of f32.sqrt fixed to the canonical NaN instead of the oracle of the host',
             r'F32\.unop host\.nan \.sqrt', 'F32.unop (fun _ _ _ => 0#64) .sqrt'),
            ('float-demote-dropped', 'f32.demote_f64 summarised as a truncation of the bits',
             r'\(F32\.demote host\.nan l1\)', '(BitVec.setWidth 32 l1)')):
        if repl is None:
            # keep the continuation, claim that a NaN or out-of-range operand gives 0
            fn = lambda m: m.group(0).replace(') (.trap ⟨mem, [], w⟩) := by', ') (.ok [.i32 0#32] ⟨mem, [], w⟩) := by')
        else:
            fn = (lambda r: lambda m: r)(repl)
        s1, nm = sub_first(src, pat, fn)
        yield (cid, desc, s1, ('reject-incl', {nm}))


# vector instructions: lane arithmetic, saturation, shuffles, lane access, loads and stores
SIMD_CTL = """(module (memory 1)
  (func (export "add") (param v128 v128) (result v128) (i16x8.add (local.get 0) (local.get 1)))
  (func (export "sat") (param v128 v128) (result v128) (i8x16.sub_sat_u (local.get 0) (local.get 1)))
  (func (export "shuf") (param v128 v128) (result v128)
    (i8x16.shuffle 0 1 2 3 20 21 22 23 8 9 10 11 28 29 30 31 (local.get 0) (local.get 1)))
  (func (export "ext") (param v128) (result i32) (i8x16.extract_lane_s 5 (local.get 0)))
  (func (export "fadd") (param v128 v128) (result v128) (f32x4.add (local.get 0) (local.get 1)))
  (func (export "ld") (param i32) (result v128) (v128.load16x4_u offset=4 (local.get 0)))
  (func (export "st") (param i32 v128) (v128.store32_lane offset=8 2 (local.get 0) (local.get 1)))
  (func (export "k") (result v128) (v128.const i32x4 1 2 3 4)))
"""


def simd_controls(ns):
    """vector instructions: a lifter that misstates the operation, the lane shape, the operand
    order, the signedness, a lane index, a constant, the trap or the NaN choice must be rejected"""
    wat, wasm = os.path.join(CTL, 'simd-ctl.wat'), os.path.join(CTL, 'simd-ctl.wasm')
    open(wat, 'w').write(SIMD_CTL)
    subprocess.run(['node', os.path.join(ROOT, 'wat2wasm.js'), os.path.join(TOP, 'tools', 'node_modules', 'wabt'), wat, wasm],
                   check=True, capture_output=True)
    src = ModuleLifter(open(wasm, 'rb').read(), ns).lift()
    yield ('simd-unmodified', 'module of vector instructions', src, ('accept',))
    for cid, desc, pat, repl in (
            ('simd-wrong-shape', 'i16x8.add summarised as i32x4.add', r'\(\.add \.i16x8\)', '(.add .i32x4)'),
            ('simd-wrong-operation', 'i16x8.add summarised as a subtraction', r'\(\.add \.i16x8\)', '(.sub .i16x8)'),
            ('simd-swapped-operands', 'the operands of i8x16.sub_sat_u exchanged',
             r'\(\.subSat \.i8x16 false\) l0 l1', '(.subSat .i8x16 false) l1 l0'),
            ('simd-wrong-signedness', 'i8x16.sub_sat_u summarised as the signed one', r'\.subSat \.i8x16 false', '.subSat .i8x16 true'),
            ('simd-wrong-shuffle', 'one index of i8x16.shuffle changed', r'\(\.shuffle \[0, 1, 2, 3, 20', '(.shuffle [0, 1, 2, 3, 21'),
            ('simd-wrong-lane', 'i8x16.extract_lane_s 5 summarised as lane 6', r'V128\.get 8 5 l0', 'V128.get 8 6 l0'),
            ('simd-lane-zero-extended', 'the sign extension of i8x16.extract_lane_s dropped',
             r'BitVec\.signExtend 32 \(V128\.get 8 5', 'BitVec.setWidth 32 (V128.get 8 5'),
            ('simd-nan-fixed', 'the NaN choice of f32x4.add fixed instead of the oracle of the host',
             r'V128\.bin host\.nan \(\.float \.w32 \.add\)', 'V128.bin (fun _ _ _ => 0#64) (.float .w32 .add)'),
            ('simd-load-width', 'v128.load16x4_u summarised as an extension of bytes', r'V128\.widen \.i32x4 false', 'V128.widen .i16x8 false'),
            ('simd-store-lane', 'v128.store32_lane 2 summarised as a store of lane 1', r'V128\.get 32 2 l1', 'V128.get 32 1 l1'),
            ('simd-wrong-constant', 'one bit of v128.const changed', r'316912650112397582603894390785#128', '316912650112397582603894390784#128')):
        s1, nm = sub_first(src, pat, (lambda r: lambda m: r)(repl))
        yield (cid, desc, s1, ('reject-incl', {nm}))
    # the frame analysis has to see that a vector store writes memory
    data = open(wasm, 'rb').read()
    ml = ModuleLifter(data, ns)
    ml.frame_tamper = lambda eff, tsup: ([(False, False, False, 0, 0) if f == 6 else e for f, e in enumerate(eff)], tsup)
    yield ('simd-frame-store-dropped', 'the effect of a function with a vector store claimed to be empty',
           ml.lift(), ('reject-incl', {'f6.frame_ok', 'decode_eq'}))


# instructions on references, tables and segments
TABLE_CTL = """(module (memory 1) (table $t 4 9 funcref) (table $x 3 externref) (elem $e func $f $g) (data $d "abc")
  (func $f) (func $g)
  (func (export "get") (param i32) (result externref) (table.get $x (local.get 0)))
  (func (export "null") (param i32) (result i32) (ref.is_null (table.get $t (local.get 0))))
  (func (export "set") (param i32) (table.set $t (local.get 0) (ref.func $g)))
  (func (export "copy") (param i32 i32 i32) (table.copy $t $t (local.get 0) (local.get 1) (local.get 2)))
  (func (export "init") (param i32 i32 i32) (table.init $t $e (local.get 0) (local.get 1) (local.get 2)))
  (func (export "minit") (param i32 i32 i32) (memory.init $d (local.get 0) (local.get 1) (local.get 2)))
  (func (export "pick") (param externref externref i32) (result externref)
    (select (result externref) (local.get 0) (local.get 1) (local.get 2)))
  (func (export "drop") (elem.drop $e)))
"""


def table_controls(ns):
    """references, tables and segments: a wrong table, segment, operand order, function, test or
    instruction must be rejected"""
    wat, wasm = os.path.join(CTL, 'table-ctl.wat'), os.path.join(CTL, 'table-ctl.wasm')
    open(wat, 'w').write(TABLE_CTL)
    subprocess.run([os.environ.get('WASM_TOOLS', 'wasm-tools'), 'parse', wat, '-o', wasm], check=True)
    src = ModuleLifter(open(wasm, 'rb').read(), ns).lift()
    yield ('table-unmodified', 'module of table instructions', src, ('accept',))
    for cid, desc, pat, repl in (
            ('table-wrong-index', 'table.get summarised as one of the other table', r'\(\.tableGet 1\)', '(.tableGet 0)'),
            ('table-is-null-negated', 'ref.is_null summarised as its negation', r'I32\.ofBool \(Option\.isNone', 'I32.ofBool (Option.isSome'),
            ('table-wrong-function', 'ref.func summarised as the function before it', r'\(some \(host\.inst, 1\)\)', '(some (host.inst, 0))'),
            ('table-fixed-instance', 'the instance of ref.func fixed to 0', r'\(some \(host\.inst, 1\)\)', '(some (0, 1))'),
            ('table-swapped-operands', 'source and destination of table.copy exchanged',
             r'\(\.tableCopy 0 0\) \[\.i32 l0, \.i32 l1,', '(.tableCopy 0 0) [.i32 l1, .i32 l0,'),
            ('table-init-as-memory-init', 'table.init summarised as memory.init', r'\(\.tableInit 0 0\)', '(.memoryInit 0)'),
            ('table-drop-forgotten', 'elem.drop summarised as data.drop', r'\(\.elemDrop 0\)', '(.dataDrop 0)'),
            ('table-select-swapped', 'the operands of a select on references exchanged', r'then l1 else l0', 'then l0 else l1')):
        s1, nm = sub_first(src, pat, (lambda r: lambda m: r)(repl))
        yield (cid, desc, s1, ('reject-incl', {nm}))


# a function whose result depends on the stack pointer: it stores the address of a local
SUMMARY_LEAK = '''(module (memory 1) (global $sp (mut i32) (i32.const 65536))
  (func (export "leak") (param i32) (local i32)
    global.get $sp i32.const 16 i32.sub local.tee 1 global.set $sp
    local.get 1 i32.const 7 i32.store offset=12
    local.get 0 local.get 1 i32.const 12 i32.add i32.store
    local.get 1 i32.const 16 i32.add global.set $sp))
'''

# two builds for the property controls: `div` traps in the first and not in the second, `twice`
# computes something else in the second; the other three are equivalent, written differently
PROVE_A = '''(module (memory 1)
  (func (export "div") (param i32 i32) (result i32) local.get 0 local.get 1 i32.div_u)
  (func (export "safe_div") (param i32 i32) (result i32)
    (if (result i32) (local.get 1) (then (i32.div_u (local.get 0) (local.get 1))) (else (i32.const 0))))
  (func (export "peek") (param i32) (result i32) local.get 0 i32.load)
  (func (export "inc") (param i32) (result i32) local.get 0 i32.const 1 i32.add)
  (func (export "twice") (param i32) (result i32) local.get 0 local.get 0 i32.add))
'''
PROVE_L = '''(module
  (func $sq (param i32) (result i32) (i32.mul (local.get 0) (local.get 0)))
  (func $safe_div (param i32 i32) (result i32)
    (if (result i32) (i32.eqz (local.get 1)) (then (i32.const 0)) (else (i32.div_u (local.get 0) (local.get 1)))))
  ;; counted loop, no trap
  (func (export "sum_to") (param $n i32) (result i32) (local $i i32) (local $s i32)
    (block $out
      (loop $top
        (br_if $out (i32.ge_u (local.get $i) (local.get $n)))
        (local.set $s (i32.add (local.get $s) (local.get $i)))
        (local.set $i (i32.add (local.get $i) (i32.const 1)))
        (br $top)))
    (local.get $s))
  ;; gcd: the divisor is tested before each division
  (func (export "gcd") (param $a i32) (param $b i32) (result i32) (local $t i32)
    (block $out
      (loop $top
        (br_if $out (i32.eqz (local.get $b)))
        (local.set $t (i32.rem_u (local.get $a) (local.get $b)))
        (local.set $a (local.get $b))
        (local.set $b (local.get $t))
        (br $top)))
    (local.get $a))
  ;; divides by an argument that never changes: traps exactly when it is zero and n > 0
  (func (export "div_acc") (param $n i32) (param $d i32) (result i32) (local $i i32) (local $s i32)
    (block $out
      (loop $top
        (br_if $out (i32.ge_u (local.get $i) (local.get $n)))
        (local.set $s (i32.add (local.get $s) (i32.div_u (local.get $i) (local.get $d))))
        (local.set $i (i32.add (local.get $i) (i32.const 1)))
        (br $top)))
    (local.get $s))
  ;; two loops one after the other, the second calls functions without loops
  (func (export "two") (param $n i32) (param $m i32) (result i32) (local $i i32) (local $s i32)
    (block $out
      (loop $top
        (br_if $out (i32.ge_u (local.get $i) (local.get $n)))
        (local.set $s (i32.add (local.get $s) (call $sq (local.get $i))))
        (local.set $i (i32.add (local.get $i) (i32.const 1)))
        (br $top)))
    (local.set $i (i32.const 0))
    (block $out2
      (loop $top2
        (br_if $out2 (i32.ge_u (local.get $i) (local.get $m)))
        (local.set $s (i32.add (local.get $s) (call $safe_div (local.get $s) (local.get $i))))
        (local.set $i (i32.add (local.get $i) (i32.const 1)))
        (br $top2)))
    (local.get $s))
  ;; unreachable inside the loop on a path that can be taken
  (func (export "bad") (param $n i32) (result i32) (local $i i32)
    (block $out
      (loop $top
        (br_if $out (i32.ge_u (local.get $i) (local.get $n)))
        (if (i32.eq (local.get $i) (i32.const 1000)) (then unreachable))
        (local.set $i (i32.add (local.get $i) (i32.const 1)))
        (br $top)))
    (local.get $i))
  ;; i64 collatz step count with a guard
  (func (export "collatz") (param $x i64) (result i32) (local $c i32)
    (block $out
      (loop $top
        (br_if $out (i64.le_u (local.get $x) (i64.const 1)))
        (if (i64.eqz (i64.and (local.get $x) (i64.const 1)))
          (then (local.set $x (i64.div_u (local.get $x) (i64.const 2))))
          (else (local.set $x (i64.add (i64.mul (local.get $x) (i64.const 3)) (i64.const 1)))))
        (local.set $c (i32.add (local.get $c) (i32.const 1)))
        (br $top)))
    (local.get $c))
)
'''

PROVE_B = '''(module (memory 1)
  (func (export "div") (param i32 i32) (result i32)
    (if (result i32) (local.get 1) (then (i32.div_u (local.get 0) (local.get 1))) (else (i32.const 0))))
  (func (export "safe_div") (param i32 i32) (result i32)
    (block (result i32) (i32.const 0) (br_if 0 (i32.eqz (local.get 1))) (drop) (i32.div_u (local.get 0) (local.get 1))))
  (func (export "peek") (param i32) (result i32) (i32.load offset=0 (local.get 0)))
  (func (export "inc") (param i32) (result i32) (i32.sub (local.get 0) (i32.const -1)))
  (func (export "twice") (param i32) (result i32) (i32.mul (local.get 0) (i32.const 3))))
'''

# data segments in an equivalence: `pick` reads a table in the first build and is a `br_table`
# (`pick`, `pick2`) or a chain of comparisons (`pick3`) in the second; `pick2` returns 31 where
# the table has 30.  PROVE_DC is PROVE_DB with a data segment that contradicts the table.
PROVE_DA = r"""(module (memory 1)
  (data (i32.const 64) "\0a\00\00\00\14\00\00\00\1e\00\00\00\28\00\00\00")
  (func $t (param i32) (result i32)
    (if (result i32) (i32.lt_u (local.get 0) (i32.const 4))
      (then (i32.load (i32.add (i32.const 64) (i32.shl (local.get 0) (i32.const 2)))))
      (else (i32.const 0))))
  (func (export "pick") (param i32) (result i32) (call $t (local.get 0)))
  (func (export "pick2") (param i32) (result i32) (call $t (local.get 0)))
  (func (export "pick3") (param i32) (result i32) (call $t (local.get 0))))
"""
_PICK = """  (func (export "%s") (param i32) (result i32)
    (block $d (block $3 (block $2 (block $1 (block $0
      (br_table $0 $1 $2 $3 $d (local.get 0)))
      (return (i32.const 10))) (return (i32.const 20))) (return (i32.const %d))) (return (i32.const 40)))
    (i32.const 0))
"""
_PICK3 = """  (func (export "pick3") (param i32) (result i32)
    (if (i32.eqz (local.get 0)) (then (return (i32.const 10))))
    (if (i32.eq (local.get 0) (i32.const 1)) (then (return (i32.const 20))))
    (if (i32.eq (local.get 0) (i32.const 2)) (then (return (i32.const 30))))
    (if (i32.eq (local.get 0) (i32.const 3)) (then (return (i32.const 40))))
    (i32.const 0))
"""
PROVE_DB = '(module (memory 1)\n' + _PICK % ('pick', 30) + _PICK % ('pick2', 31) + _PICK3 + ')\n'
PROVE_DC = '(module (memory 1)\n  (data (i32.const 72) "\\ff")\n' + _PICK % ('pick', 30) + _PICK % ('pick2', 31) + _PICK3 + ')\n'

# the whole state (`FRes.state`): every pair but `geth` returns the same and traps alike (equivalent
# on the observations); `put2`, `setg2`, `setg3` and `trapw` leave another memory or global behind.
# `getg` reads the corresponding global in both builds (proved: corresponding globals start
# equal), `geth` another one (not proved)
PROVE_SA = """(module (memory 1)
  (global $g (mut i32) (i32.const 0))
  (global $h (mut i32) (i32.const 0))
  (func (export "put") (param i32 i32) (i32.store (local.get 0) (local.get 1)))
  (func (export "put2") (param i32 i32) (i32.store (local.get 0) (local.get 1)))
  (func (export "setg") (param i32) (result i32) (global.set $g (local.get 0)) (local.get 0))
  (func (export "setg2") (param i32) (result i32) (global.set $g (local.get 0)) (local.get 0))
  (func (export "setg3") (param i32) (result i32) (global.set $g (local.get 0)) (local.get 0))
  (func (export "trapw") (param i32) (i32.store (i32.const 0) (local.get 0)) unreachable)
  (func (export "getg") (result i32) (global.get $g))
  (func (export "geth") (result i32) (global.get $h)))
"""
PROVE_SB = """(module (memory 1)
  (global $g (mut i32) (i32.const 0))
  (global $h (mut i32) (i32.const 0))
  (func (export "put") (param i32 i32) (i32.store offset=0 (local.get 0) (i32.or (local.get 1) (i32.const 0))))
  (func (export "put2") (param i32 i32) (i32.store (local.get 0) (i32.add (local.get 1) (i32.const 1))))
  (func (export "setg") (param i32) (result i32) (global.set $g (i32.xor (local.get 0) (i32.const 0))) (global.get $g))
  (func (export "setg2") (param i32) (result i32) (global.set $g (i32.add (local.get 0) (i32.const 1))) (local.get 0))
  (func (export "setg3") (param i32) (result i32) (global.set $h (local.get 0)) (local.get 0))
  (func (export "trapw") (param i32) unreachable)
  (func (export "getg") (result i32) (global.get $g))
  (func (export "geth") (result i32) (global.get $g)))
"""

# calls through a table: the second build has the same three functions, written differently, and
# a fourth entry; `apply` differs at index 3 (a trap against x + 1), `apply_guarded` tests the
# index first, `apply_one` calls entry 1 in the first build and entry 2 in the second
PROVE_IA = """(module (memory 1)
  (type $ii (func (param i32) (result i32)))
  (table 3 funcref)
  (elem (i32.const 0) $inc $dbl $neg)
  (func $inc (type $ii) (i32.add (local.get 0) (i32.const 1)))
  (func $dbl (type $ii) (i32.add (local.get 0) (local.get 0)))
  (func $neg (type $ii) (i32.sub (i32.const 0) (local.get 0)))
  (func (export "apply") (param i32 i32) (result i32) (call_indirect (type $ii) (local.get 1) (local.get 0)))
  (func (export "apply_guarded") (param i32 i32) (result i32) (call_indirect (type $ii) (local.get 1) (local.get 0)))
  (func (export "apply_one") (param i32) (result i32) (call_indirect (type $ii) (local.get 0) (i32.const 1))))
"""
PROVE_IB = """(module (memory 1)
  (type $ii (func (param i32) (result i32)))
  (table 4 funcref)
  (elem (i32.const 0) $inc $dbl $neg $inc)
  (func $inc (type $ii) (i32.sub (local.get 0) (i32.const -1)))
  (func $dbl (type $ii) (i32.shl (local.get 0) (i32.const 1)))
  (func $neg (type $ii) (i32.sub (i32.const 0) (local.get 0)))
  (func (export "apply") (param i32 i32) (result i32) (call_indirect (type $ii) (local.get 1) (local.get 0)))
  (func (export "apply_guarded") (param i32 i32) (result i32)
    (if (result i32) (i32.lt_u (local.get 0) (i32.const 3))
      (then (call_indirect (type $ii) (local.get 1) (local.get 0))) (else unreachable)))
  (func (export "apply_one") (param i32) (result i32) (call_indirect (type $ii) (local.get 0) (i32.const 2))))
"""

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


# a program of three modules for the link certificate
LINK_CTL = {
    'a': """(module
  (type $ii (func (param i32) (result i32)))
  (memory (export "mem") 1)
  (table (export "tab") 4 funcref)
  (global (export "x") (mut i32) (i32.const 7))
  (global (export "y") (mut i32) (i32.const 9))
  (func $f (export "f") (param i32) (result i32) (i32.add (local.get 0) (global.get 0)))
  (func $g (export "g") (param i32) (result i32) (i32.mul (local.get 0) (global.get 1)))
  (func (export "h") (param i64) (result i64) (local.get 0))
  (elem (i32.const 0) $f $g))""",
    'b': """(module
  (type $ii (func (param i32) (result i32)))
  (import "a" "f" (func $f (param i32) (result i32)))
  (import "env" "out" (func $out (param i32)))
  (import "a" "mem" (memory 1))
  (import "a" "tab" (table 4 funcref))
  (import "a" "x" (global $x (mut i32)))
  (func (export "run") (param i32) (result i32)
    (call $out (local.get 0))
    (global.set $x (i32.load (i32.const 0)))
    (call_indirect (type $ii) (call $f (local.get 0)) (i32.const 1))))""",
    'c': """(module
  (type $ii (func (param i32) (result i32)))
  (import "b" "run" (func $run (param i32) (result i32)))
  (table 2 funcref)
  (func $twice (param i32) (result i32) (call $run (call $run (local.get 0))))
  (elem (i32.const 0) $twice)
  (func (export "go") (param i32) (result i32) (call_indirect (type $ii) (local.get 0) (i32.const 0))))""",
    # the same importer, asking for what `a` does not export in that form
    'b_type': """(module
  (import "a" "h" (func $f (param i32) (result i32)))
  (import "env" "out" (func $out (param i32)))
  (import "a" "mem" (memory 1))
  (import "a" "tab" (table 4 funcref))
  (import "a" "x" (global $x (mut i32)))
  (func (export "run") (param i32) (result i32) (call $out (local.get 0)) (call $f (local.get 0))))""",
    'b_limits': """(module
  (import "a" "f" (func $f (param i32) (result i32)))
  (import "env" "out" (func $out (param i32)))
  (import "a" "mem" (memory 2))
  (import "a" "tab" (table 4 funcref))
  (import "a" "x" (global $x (mut i32)))
  (func (export "run") (param i32) (result i32) (call $out (local.get 0)) (call $f (local.get 0))))""",
    'b_const': """(module
  (import "a" "f" (func $f (param i32) (result i32)))
  (import "env" "out" (func $out (param i32)))
  (import "a" "mem" (memory 1))
  (import "a" "tab" (table 4 funcref))
  (import "a" "x" (global $x i32))
  (func (export "run") (param i32) (result i32) (call $out (local.get 0)) (call $f (global.get $x))))""",
}


def link_controls():
    """the link certificate: a layout other than the one `Link.link` computes is rejected,
    and so is any layout for a program that does not link.
    Yields (id, description, modules, tamper, layout_of, accept?)"""
    from wasm2lean import link as WL, wasmparse
    w = {}
    for n, text in LINK_CTL.items():
        wat = os.path.join(CTL, 'link-%s.wat' % n)
        w[n] = os.path.join(CTL, 'link-%s.wasm' % n)
        open(wat, 'w').write(text)
        subprocess.run(['node', os.path.join(ROOT, 'wat2wasm.js'), os.path.join(TOP, 'tools', 'node_modules', 'wabt'), wat, w[n]],
                       check=True, capture_output=True)
    good = [('a', w['a']), ('b', w['b']), ('c', w['c'])]

    def good_layout():
        return WL.layout([(n.encode(), wasmparse.parse(open(f, 'rb').read())) for n, f in good])
    lay = good_layout()
    # what the controls below rely on
    assert lay['insts'][1]['funcs'] == [('inst', 0, 0), ('ext',)] and lay['insts'][1]['mem'] == 0, lay
    assert lay['insts'][1]['globals'] == [0] and lay['insts'][0]['priv'] is False and lay['insts'][2]['priv'] is True, lay

    def at(i, key, val):
        def t(lay):
            lay['insts'][i][key] = val
        return t

    def top(key, val):
        def t(lay):
            lay[key] = val
        return t
    yield ('link-unmodified', 'three modules: imported functions, memory, table and global, an import from outside, a table of its own',
           good, None, None, True)
    yield ('link-wrong-function', 'an import bound to another function of the right instance and type', good,
           at(1, 'funcs', [('inst', 0, 1), ('ext',)]), None, False)
    yield ('link-wrong-instance', 'an import of `b` bound to a function of `c`', good, at(2, 'funcs', [('inst', 0, 0)]), None, False)
    yield ('link-outside-claimed-inside', 'an import that no module provides bound to a function of the program', good,
           at(1, 'funcs', [('inst', 0, 0), ('inst', 0, 1)]), None, False)
    yield ('link-inside-claimed-outside', 'an import that another module provides claimed to go outside', good,
           at(1, 'funcs', [('ext',), ('ext',)]), None, False)
    yield ('link-memory-not-shared', 'an imported memory claimed to be a memory of its own', good, at(1, 'mem', 1), None, False)
    yield ('link-global-wrong-address', 'an imported global bound to another global of the exporting instance', good,
           at(1, 'globals', [1]), None, False)
    yield ('link-shared-table-claimed-own', 'the table two instances see claimed to be private to the one that defines it '
           '(its frame contracts would then be used where they do not hold)', good, at(0, 'priv', True), None, False)
    yield ('link-own-table-claimed-shared', 'a private table claimed shared (harmless, but not what linking computes)', good,
           at(2, 'priv', False), None, False)
    yield ('link-memory-limits', 'the limits recorded for the shared memory changed', good, top('mems', [(2, None)]), None, False)
    for cid, bn, desc in (('link-type-mismatch', 'b_type', 'an import whose function type differs from the export: the program does not link'),
                          ('link-limits-mismatch', 'b_limits', 'an import asking for a larger memory than the export has: the program does not link'),
                          ('link-mutability-mismatch', 'b_const', 'a mutable global imported as a constant: the program does not link')):
        yield (cid, desc + '; the layout of the program that does link is claimed', [('a', w['a']), ('b', w[bn]), ('c', w['c'])],
               None, good_layout, False)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--name', default='controls-' + time.strftime('%Y%m%d-%H%M%S'))
    ap.add_argument('--only', default=None)
    ap.add_argument('--wasm', default=os.path.join(ROOT, 'build', 'c', 'gcd_lcm__clang-O2.wasm'))
    ap.add_argument('--data-wasm', default=os.path.join(ROOT, 'build', 'c', 'switch_dense__clang-O2.wasm'))
    ap.add_argument('--frame-wasm', default=os.path.join(ROOT, 'build', 'c', 'callback__clang-O0.wasm'))
    ap.add_argument('--host-wasm', default=os.path.join(ROOT, 'build', 'wat', 'w_host__wat.wasm'))
    ap.add_argument('--summary-wasm', default=os.path.join(ROOT, 'build', 'c', 'outparams__clang-O0.wasm'))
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
    dwasm = open(a.data_wasm, 'rb').read()
    todo = list(controls(src, data, 'Ctl')) + list(composed_controls(data, 'Ctl')) + list(data_controls(dwasm, 'CtlD'))
    todo += list(frame_controls(open(a.frame_wasm, 'rb').read(), open(a.host_wasm, 'rb').read(), 'CtlF'))
    todo += list(float_controls('CtlFl'))
    todo += list(simd_controls('CtlV'))
    todo += list(table_controls('CtlTb'))
    todo += list(host_controls('CtlH'))
    todo += list(trap_controls('CtlT'))
    todo += list(wasi_controls('CtlW'))
    for cid, desc, msrc, exp in todo:
        if a.only and not re.search(a.only, cid):
            continue
        if msrc is None:
            rows.append({'id': cid, 'kind': 'control', 'description': desc, 'ok': False, 'observed': 'mutation did not apply'})
            continue
        out, t, bad, to = lean(msrc, 'Ctl_' + re.sub(r'\W', '_', cid))
        if exp[0] == 'accept':
            ok = not bad and not to and audit_clean(out)
            obs = 'accept' if ok else 'reject %s' % sorted(map(str, bad))
        elif exp[0] == 'reject-incl':
            # Lean keeps a declaration the kernel rejected as an axiom, so that later
            # declarations still elaborate.  A tampered decode fact therefore shows up
            # twice: as an error at that fact, and as a non-standard axiom of
            # `decode_eq` in the audit.  Both are required here ('decode_eq' in the
            # expectation stands for the second).
            want = exp[1] - {'decode_eq'}
            tainted = not audit_clean(out)
            ok = (not to) and bool(bad) and None not in want and want <= bad and ('decode_eq' not in exp[1] or tainted)  # noqa: E501
            obs = ('reject %s%s' % (sorted(map(str, bad))[:3], ', decode_eq tainted' if tainted else '')) if bad else ('timeout' if to else 'accept')
        else:
            ok = (not to) and bool(bad) and (exp[1] is None or bad == exp[1])
            obs = 'reject %s' % sorted(map(str, bad)) if bad else ('timeout' if to else 'accept')
        rows.append({'id': cid, 'kind': 'control', 'description': desc,
                     'expected': exp[0] + (' ' + str(sorted(map(str, exp[1]))) if len(exp) > 1 and exp[1] else ''), 'observed': obs,
                     'ok': ok, 'seconds': round(t, 1)})
    # --- the module written as several files, checked in parallel
    if not a.only or re.search(a.only, 'split'):
        for cid, desc, mut, want in (
                ('split-unmodified', 'the module as several files (file literal, code, module, equations, audit)', None, True),
                ('split-code-bit-flip', 'several files, one bit flipped in the file literal',
                 lambda files: files.update({'CtlS/Blob.lean': with_bytes(files['CtlS/Blob.lean'], bytes(
                     data[:(code_mid)] + bytes([data[code_mid] ^ 4]) + data[code_mid + 1:]))}), False)):
            secs = sections(data)
            cs = [s for s in secs if s[0] == 10][0]
            code_mid = (cs[2] + cs[3]) // 2
            ck = check.check(ModuleLifter(data, 'CtlS'), os.path.join(R.GEN, 'split_' + cid.replace('-', '_')), jobs=2,
                             split=True, mutate=mut)
            good = ck['ok'] and check.audit_clean(ck['audit'])
            rows.append({'id': cid, 'kind': 'control', 'description': desc, 'expected': 'accept' if want else 'reject',
                         'observed': 'accept (%d files)' % len(ck['files']) if good else 'reject %s' % sorted(set(map(str, ck['bad'])))[:3],
                         'ok': good == want, 'seconds': round(ck['wall'], 1)})
    # --- equations of a batch in files of their own (a function too large for one file)
    if not a.only or re.search(a.only, 'split'):
        def seg_value(files):
            """a constant changed in the first segment lemma of a file of equations"""
            def value(rhs):
                m = re.search(r'\b(\d+)#(32|64)\b', rhs)
                return rhs[:m.start()] + '%d#%s' % (int(m.group(1)) + 1, m.group(2)) + rhs[m.end():] if m else None
            for path in sorted(files, key=lambda p: [int(x) if x.isdigit() else x for x in re.split(r'(\d+)', p)]):
                if re.search(r'/F\d+_\d+\.lean$', path):
                    new, nm = mutate_theorem(files[path], value, 'seg')
                    if new:
                        files[path] = new
                        seg_value.name = nm
                        return
        seg_value.name = None
        old = (LIFT.FN_FILE_BYTES, LIFT.EQ_FILE_BYTES)
        try:
            LIFT.FN_FILE_BYTES, LIFT.EQ_FILE_BYTES = 20000, 8000
            for cid, desc, mut, want in (
                    ('split-eqs-unmodified', 'equations in files of their own, apart from the node functions (forced small)',
                     None, True),
                    ('split-eqs-wrong-value', 'a constant changed in a segment lemma in a file of equations', seg_value, False)):
                ck = check.check(ModuleLifter(data, 'CtlQ'), os.path.join(R.GEN, 'split_' + cid.replace('-', '_')), jobs=2,
                                 split=True, mutate=mut, keep_going=True)
                good = ck['ok'] and check.audit_clean(ck['audit'])
                eqf = sum(1 for p, _ in ck['files'] if re.search(r'/F\d+_\d+\.lean$', p))
                if want:
                    ok = good and eqf > 0
                else:
                    ok = (not good) and seg_value.name is not None and seg_value.name in ck['bad']
                rows.append({'id': cid, 'kind': 'control', 'description': desc,
                             'expected': 'accept' if want else 'reject [%s]' % seg_value.name,
                             'observed': ('accept (%d files, %d of equations)' % (len(ck['files']), eqf)) if good
                             else 'reject %s' % sorted(set(map(str, ck['bad'])))[:3],
                             'ok': ok, 'seconds': round(ck['wall'], 1)})
        finally:
            LIFT.FN_FILE_BYTES, LIFT.EQ_FILE_BYTES = old
    # --- link certificates: several modules as one program
    if not a.only or re.search(a.only, 'link'):
        from wasm2lean import link as WL
        for cid, desc, mods, tamper, layout_of, want in link_controls():
            if a.only and not re.search(a.only, cid) and not re.search(a.only, 'link'):
                continue
            t0 = time.time()
            r = WL.link_and_check(mods, os.path.join(R.GEN, 'link_ctl'), 'CtlL_' + re.sub(r'\W', '_', cid), jobs=2,
                                  tamper=tamper, layout_of=layout_of)
            lk = r['link']
            mods_ok = all(m['cert'] for m in r['modules'])
            good = mods_ok and bool(lk.get('ok'))
            # a rejected layout must be rejected at the certificate itself, with the modules still certified
            ok = good if want else (mods_ok and not lk.get('ok') and 'linked' in (lk.get('bad') or []))
            rows.append({'id': cid, 'kind': 'control', 'description': desc, 'expected': 'accept' if want else "reject ['linked']",
                         'observed': 'accept' if good else 'reject %s' % sorted(set(map(str, lk.get('bad') or [lk.get('error', '?')])))[:3],
                         'ok': ok, 'seconds': round(time.time() - t0, 1)})
    # --- stack-free summaries: Lean computes them; a wrong claim about the frame must not pass
    if not a.only or re.search(a.only, 'summary'):
        from wasm2lean import props
        sdata = open(a.summary_wasm, 'rb').read()
        leak_wat = os.path.join(CTL, 'summary-leak.wat')
        leak_wasm = os.path.join(CTL, 'summary-leak.wasm')
        open(leak_wat, 'w').write(SUMMARY_LEAK)
        subprocess.run(['node', os.path.join(ROOT, 'wat2wasm.js'), os.path.join(TOP, 'tools', 'node_modules', 'wabt'), leak_wat, leak_wasm],
                       check=True, capture_output=True)
        for cid, desc, d, mut, want in (
                ('summary-unmodified', 'unoptimised functions with out-parameters: stack-free summaries accepted', sdata, None, True),
                ('summary-frame-too-small', 'the dead range claimed 8 bytes smaller than the frame', sdata,
                 lambda t: t.replace('.toNat - 16)', '.toNat - 8)').replace('(hsp : 16 ≤', '(hsp : 8 ≤'), False),
                ('summary-frame-misplaced', 'the dead range claimed 16 bytes above the stack pointer', sdata,
                 lambda t: re.sub(r'\((g\d+)\.toNat - 16\) \1\.toNat', r'\1.toNat (\1.toNat + 16)', t), False),
                ('summary-no-separation', 'the search for separation hypotheses switched off', sdata,
                 lambda t: re.sub(r' around g\d+ \(g\d+\.toNat - \d+\) g\d+\.toNat', '', t), False),
                ('summary-escaping-local', 'a function that stores the address of a local through a pointer: not stack-free',
                 open(leak_wasm, 'rb').read(), None, False)):
            ml = ModuleLifter(d, 'CtlSum')
            r = props.run_stackfree(ml, os.path.join(R.GEN, cid.replace('-', '_')), jobs=1, mutate=mut)
            att = {f: st for f, st in r['functions'].items() if not st.startswith('skipped')}
            proved = sorted(f for f, st in att.items() if st.startswith('proved'))
            good = bool(att) and len(proved) == len(att)
            none = bool(att) and not proved
            rows.append({'id': cid, 'kind': 'control', 'description': desc,
                         'expected': 'all summaries proved' if want else 'no summary proved',
                         'observed': '%d of %d proved' % (len(proved), len(att)),
                         'ok': good if want else none, 'seconds': round(r['wall'], 1)})
    # --- push-button properties: Lean computes the verdicts; a wrong claim must not be counted
    if not a.only or any(re.search(a.only, k) for k in ('prove', 'equiv', 'loop')):
        from wasm2lean import prove
        pd = {}
        for nm, text in (('prove-a', PROVE_A), ('prove-b', PROVE_B), ('prove-l', PROVE_L),
                         ('prove-da', PROVE_DA), ('prove-db', PROVE_DB), ('prove-dc', PROVE_DC),
                         ('prove-sa', PROVE_SA), ('prove-sb', PROVE_SB), ('prove-ia', PROVE_IA), ('prove-ib', PROVE_IB)):
            wat, wasm = os.path.join(CTL, nm + '.wat'), os.path.join(CTL, nm + '.wasm')
            open(wat, 'w').write(text)
            subprocess.run(['node', os.path.join(ROOT, 'wat2wasm.js'), os.path.join(TOP, 'tools', 'node_modules', 'wabt'), wat, wasm],
                           check=True, capture_output=True)
            pd[nm] = open(wasm, 'rb').read()
        gen = os.path.join(R.GEN, 'prove_ctl')
        os.makedirs(gen, exist_ok=True)

        def forced(tactic, proof, extra=''):
            """the tactic of one summary replaced by a proof that Lean accepts but that is no proof"""
            def mut(t):
                assert tactic in t
                t = t.replace(tactic, proof, 1)
                return t.replace('\nset_option allowUnsafeReducibility', extra + '\nset_option allowUnsafeReducibility', 1) if extra else t
            return mut
        want_a = {'div': 'residual', 'safe_div': 'proved', 'peek': 'residual', 'inc': 'proved', 'twice': 'proved'}
        # Lean accepts an unused axiom. Its presence must still disqualify the
        # entire certificate, including any frame or summary based on it.
        t0 = time.time()
        ml = ModuleLifter(pd['prove-a'], 'CtlAudit')
        def taint(files):
            path = 'CtlAudit.lean'
            files[path] = files[path].replace('#w2l_audit CtlAudit',
                                               'axiom CtlAudit.extra : False\n#w2l_audit CtlAudit')
        ck = check.check(ml, gen, split=True, mutate=taint)
        r = prove.run_module(ml, gen, check=ck)
        good = (not ck['bad'] and ck['audit'] and 'CtlAudit.extra' in ck['audit']['axioms']
                and not ck['ok'] and not r['certified'] and not any(e.get('tree') for e in r['functions'].values()))
        rows.append({'id': 'prove-tainted-certificate', 'kind': 'control',
                     'description': 'an unused extra axiom in a lifted module',
                     'expected': 'Lean elaborates, audit rejects, no properties counted',
                     'observed': 'rejected as expected' if good else 'unexpected audit or verdict',
                     'ok': bool(good), 'seconds': round(time.time() - t0, 1)})
        for cid, desc, mut, want in (
                ('prove-trap-conditions', 'no-trap: a division and a load can trap, a guarded division cannot', None, want_a),
                ('prove-sorry-not-counted', 'the trap test of the division closed with `sorry`',
                 forced('w2l_testx [f0.sx]', 'exact Hold.of_eq (b := false) sorry'), dict(want_a, div='failed')),
                ('prove-axiom-not-counted', 'the trap test of the division closed with an axiom of the file',
                 forced('w2l_testx [f0.sx]', 'exact Hold.of_eq (b := false) (cheat _)', '\naxiom cheat (b : Bool) : b = false'),
                 dict(want_a, div='failed'))):
            t0 = time.time()
            ml = ModuleLifter(pd['prove-a'], 'CtlPrA')
            r = prove.run_module(ml, gen, jobs=1, mutate=mut)
            got = {e['name']: e.get('no_trap', {}).get('status', 'not attempted') for e in r['functions'].values()}
            rows.append({'id': cid, 'kind': 'control', 'description': desc,
                         'expected': ', '.join('%s %s' % kv for kv in sorted(want.items())),
                         'observed': ', '.join('%s %s' % kv for kv in sorted(got.items())),
                         'ok': got == want, 'seconds': round(time.time() - t0, 1)})
        # loops: the invariant is computed by Lean and proved by induction; `bad` traps at its 1001st
        # iteration, which no test of one iteration at entry sees: its proof must fail, and a
        # forced one must not be counted
        want_l = {'sum_to': 'proved', 'gcd': 'proved', 'div_acc': 'conditional', 'two': 'proved', 'bad': 'failed',
                  'collatz': 'proved'}
        for cid, desc, mut in (
                ('loop-verdicts', 'trap-freedom of loops: proved, proved under a condition, and not proved (a trap at iteration 1001)', None),
                ('loop-sorry-not-counted', 'the induction step of the loop that traps closed with `sorry`',
                 lambda t: re.sub(r'w2l_loop_cases \[ih\] \[f6\.[^\]]*\]', 'sorry', t, count=1)),
                ('loop-axiom-not-counted', 'the induction step of the loop that traps closed with an axiom of the file',
                 lambda t: re.sub(r'w2l_loop_cases \[ih\] \[f6\.[^\]]*\]', 'exact cheat _', t, count=1).replace(
                     '\nset_option allowUnsafeReducibility', '\naxiom cheat (b : Bool) : b = false\nset_option allowUnsafeReducibility', 1))):
            t0 = time.time()
            ml = ModuleLifter(pd['prove-l'], 'CtlPrL')
            r = prove.run_module(ml, gen, jobs=1, mutate=mut)
            if mut:
                src = open(os.path.join(gen, 'CtlPrL', 'Prove.lean')).read()
                assert ('sorry' in src) if 'sorry' in cid else ('exact cheat _' in src), 'the mutation did not apply'
            got = {e['name']: e.get('loop', {}).get('no_trap', {}).get('status', 'not attempted')
                   for e in r['functions'].values() if 'loop' in e}
            rows.append({'id': cid, 'kind': 'control', 'description': desc,
                         'expected': ', '.join('%s %s' % kv for kv in sorted(want_l.items())),
                         'observed': ', '.join('%s %s' % kv for kv in sorted(got.items())),
                         'ok': got == want_l, 'seconds': round(time.time() - t0, 1)})
        want_e = {'div': 'residual', 'safe_div': 'proved', 'peek': 'proved', 'inc': 'proved', 'twice': 'residual'}
        ra = prove.run_module(ModuleLifter(pd['prove-a'], 'CtlPrA'), gen, jobs=1)
        rb = prove.run_module(ModuleLifter(pd['prove-b'], 'CtlPrB'), gen, jobs=1)
        pairs = prove.match_exports(ra['prover'].m, rb['prover'].m)
        # Damage one summary, then compare using the retry's import. The lost
        # export must fail, while the unrelated exports are still comparable.
        t0 = time.time()
        damaged = prove.run_module(ModuleLifter(pd['prove-a'], 'CtlRetry'), gen,
                                   mutate=lambda t: t.replace('w2l_testx [f0.sx]', 'fail', 1))
        result = prove.run_equiv(damaged, rb, pairs, gen, name='CtlCompareRetry')
        got = {e['label']: e['status'] for e in result['pairs']}
        again = damaged.get('again', {})
        rows.append({'id': 'equiv-retry-isolation', 'kind': 'control',
                     'description': 'a broken summary must not erase unrelated build comparisons',
                     'expected': 'drop f0 only, preserve the four other verdicts',
                     'observed': str(got), 'ok': bool(again.get('olean') and again['left_out'] == [0]
                         and damaged['functions'][0]['no_trap']['status'] == 'failed'
                         and got == dict(want_e, div='failed')), 'seconds': round(time.time() - t0, 1)})
        k_div = [p[0] for p in pairs].index('div')
        for cid, desc, mut, want in (
                ('equiv-verdicts', 'equivalence: a build that traps against one that does not, and 2x against 3x, are not proved',
                 None, want_e),
                ('equiv-sorry-not-counted', 'the comparison of the two divisions closed with `sorry`',
                 lambda t: t.replace('w2l_eqx [CtlPrA.f0.obsx, CtlPrB.f0.obsx]', 'exact Hold.of_eq (b := True) sorry', 1),
                 dict(want_e, div='failed'))):
            t0 = time.time()
            r = prove.run_equiv(ra, rb, pairs, gen, mutate=mut, name='CtlPrEq_' + cid.replace('-', '_'))
            got = {e['label']: e['status'] for e in r['pairs']}
            rows.append({'id': cid, 'kind': 'control', 'description': desc,
                         'expected': ', '.join('%s %s' % kv for kv in sorted(want.items())),
                         'observed': ', '.join('%s %s' % kv for kv in sorted(got.items())),
                         'ok': got == want and pairs[k_div][0] == 'div', 'seconds': round(time.time() - t0, 1)})
        # data segments as hypotheses: offered only where the two builds do not contradict each other
        rda = prove.run_module(ModuleLifter(pd['prove-da'], 'CtlPrDA'), gen, jobs=1)
        for cid, desc, other, ns, want, offered in (
                ('equiv-data', 'a table in a data segment against the same values in the code: proved under the '
                 'hypothesis that the segment is in the memory; a wrong value (31 for 30) is not proved',
                 'prove-db', 'CtlPrDB', {'pick': 'proved', 'pick2': 'residual', 'pick3': 'proved'}, True),
                ('equiv-data-contradiction', 'the second build has a data segment that contradicts the table: no data '
                 'hypothesis is offered (both together would be false and prove anything), nothing is proved',
                 'prove-dc', 'CtlPrDC', {'pick': 'residual', 'pick2': 'residual', 'pick3': 'residual'}, False)):
            t0 = time.time()
            rdb = prove.run_module(ModuleLifter(pd[other], ns), gen, jobs=1)
            dpairs = prove.match_exports(rda['prover'].m, rdb['prover'].m)
            r = prove.run_equiv(rda, rdb, dpairs, gen, name='CtlPrEq_' + cid.replace('-', '_'))
            got = {e['label']: e['status'] for e in r['pairs']}
            used = {e['label']: bool(e.get('data')) for e in r['pairs'] if e['status'] == 'proved'}
            has = bool(prove.data_hyps(rda['prover'], rdb['prover'])[0])
            rows.append({'id': cid, 'kind': 'control', 'description': desc,
                         'expected': ', '.join('%s %s' % kv for kv in sorted(want.items())) + '; data hypothesis %s' % ('offered and used' if offered else 'not offered'),
                         'observed': ', '.join('%s %s' % kv for kv in sorted(got.items())) + '; data hypothesis %s' % (
                             ('offered and used' if used and all(used.values()) else 'offered') if has else 'not offered'),
                         'ok': got == want and has == offered and (not offered or (bool(used) and all(used.values()))),
                         'seconds': round(time.time() - t0, 1)})
        # the whole state: proved where memory and globals agree too, not where only the observations do
        rsa = prove.run_module(ModuleLifter(pd['prove-sa'], 'CtlStA'), gen, jobs=1)
        rsb = prove.run_module(ModuleLifter(pd['prove-sb'], 'CtlStB'), gen, jobs=1)
        spairs = prove.match_exports(rsa['prover'].m, rsb['prover'].m)
        want_o = dict({k: 'proved' for k in ('put', 'put2', 'setg', 'setg2', 'setg3', 'trapw', 'getg')}, geth='residual')
        want_s = {'put': 'proved', 'put2': 'residual', 'setg': 'proved', 'setg2': 'residual', 'setg3': 'residual',
                  'trapw': 'residual', 'getg': 'proved', 'geth': 'residual'}
        k_put2 = [p[0] for p in spairs].index('put2')
        for cid, desc, mut, ws in (
                ('equiv-state', 'whole state: a different value stored, a global set to another value or another '
                 'global set, a write before a trap: equivalent on the observations, not on the whole state; '
                 'a global read against the corresponding one proved, against another one not',
                 None, want_s),
                ('equiv-state-sorry-not-counted', 'the whole-state comparison of the two `put2` closed with `sorry`',
                 lambda t: t.replace('w2l_eqs [CtlStA.f%d.sx, CtlStB.f%d.sx]' % (spairs[k_put2][1], spairs[k_put2][2]),
                                     'exact Hold.of_eq (b := True) sorry', 1),
                 dict(want_s, put2='failed'))):
            t0 = time.time()
            r = prove.run_equiv(rsa, rsb, spairs, gen, mutate=mut, name='CtlPrEq_' + cid.replace('-', '_'))
            go = {e['label']: e['status'] for e in r['pairs']}
            gs = {e['label']: e.get('state', {}).get('status', 'not attempted') for e in r['pairs']}
            if mut:
                assert 'exact Hold.of_eq (b := True) sorry' in open(os.path.join(gen, r['file'])).read(), 'the mutation did not apply'
            rows.append({'id': cid, 'kind': 'control', 'description': desc,
                         'expected': 'observations all proved but geth; state ' + ', '.join('%s %s' % kv for kv in sorted(ws.items())),
                         'observed': 'observations %s; state ' % ('all proved but geth' if go == want_o else go) +
                                     ', '.join('%s %s' % kv for kv in sorted(gs.items())),
                         'ok': go == want_o and gs == ws, 'seconds': round(time.time() - t0, 1)})
        # calls through a table: the table is read by evaluation in the kernel, its bound included
        want_i = {'apply': 'residual', 'apply_guarded': 'proved', 'apply_one': 'residual'}
        rib = prove.run_module(ModuleLifter(pd['prove-ib'], 'CtlInB'), gen, jobs=1)

        def wrong_table(t):
            m = re.search(r'(theorem ci\d+\.tab : ∀ k, lookupT module .*? k = )\[some (\d+), some (\d+)', t)
            assert m, 'the mutation did not apply'
            return t.replace(m.group(0), '%s[some %s, some %s' % (m.group(1), m.group(3), m.group(2)), 1)
        for cid, desc, mut, want in (
                ('equiv-indirect', 'calls through a table: the same entries written differently are proved; '
                 'an index past the end of the shorter table and another entry are not', None, want_i),
                ('equiv-indirect-wrong-table', 'the lemma that reads the table claims two entries swapped',
                 wrong_table, {k: 'failed' for k in want_i})):
            t0 = time.time()
            ria = prove.run_module(ModuleLifter(pd['prove-ia'], 'CtlInA'), gen, jobs=1, mutate=mut)
            ipairs = prove.match_exports(ria['prover'].m, rib['prover'].m)
            r = prove.run_equiv(ria, rib, ipairs, gen, name='CtlPrEq_' + cid.replace('-', '_'))
            got = {e['label']: e['status'] for e in r['pairs']}
            gs = {e['label']: e.get('state', {}).get('status', 'not attempted') for e in r['pairs']}
            summ = sorted(e['name'] for e in ria['functions'].values() if e.get('tree'))
            rows.append({'id': cid, 'kind': 'control', 'description': desc,
                         'expected': ', '.join('%s %s' % kv for kv in sorted(want.items())) + ' (also on the whole state)',
                         'observed': ', '.join('%s %s' % kv for kv in sorted(got.items())) +
                                     ('' if gs == got else '; state ' + ', '.join('%s %s' % kv for kv in sorted(gs.items()))) +
                                     ('; summaries of the first build %s' % summ if mut else ''),
                         'ok': got == want and gs == want and (not mut or not any(x.startswith('apply') for x in summ)),
                         'seconds': round(time.time() - t0, 1)})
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
