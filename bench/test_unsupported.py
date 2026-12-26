#!/usr/bin/env python3
"""What wasm2lean does with code it has no semantics for: the table of docs/UNSUPPORTED.md.

  python3 bench/test_unsupported.py [CASE ...]

Every case is a tiny module that is valid under the proposal it uses.  Three answers are allowed:

  refused      the parser says why, no Lean file is written, exit status 1
  partial      the module is lifted, the instruction becomes the leaf `.unsupported`, which the
               kernel checks; `check` says NOT certified, exit status 1; the interpreter stops
               with `unsupported`
  embedder     lifted and certified, as a call to whoever manages the tables; an interpreter
               whose host leaves the tables private stops with `unsupported`

`fine` marks the neighbours that are supported, so that the border itself is tested.
Exit status 1 on any other answer, and when docs/UNSUPPORTED.md does not name a case.
"""
import os, re, subprocess, sys, tempfile
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
WT = os.environ.get('WASM_TOOLS', os.path.join(ROOT, 'tools', 'wasm-tools', 'wasm-tools'))
RUN = os.path.join(ROOT, 'lean', '.lake', 'build', 'bin', 'w2lrun')
F = '(func (export "f")'
CASES = {
    # case: (answer, text in the message for `refused`, module)
    'relaxed-simd':       ('partial', '', F + ' (drop (i8x16.relaxed_swizzle (v128.const i64x2 0 0) (v128.const i64x2 0 0))))'),
    'atomic-load':        ('partial', '', '(memory 1) ' + F + ' (drop (i32.atomic.load (i32.const 0))))'),
    'atomic-fence':       ('partial', '', F + ' atomic.fence)'),
    'shared-memory':      ('refused', 'limits flag 3', '(memory 1 1 shared) ' + F + ')'),
    'return-call':        ('partial', '', '(func $g) ' + F + ' return_call $g)'),
    'return-call-indirect': ('partial', '', '(type $t (func)) (table 1 funcref) ' + F + ' i32.const 0 return_call_indirect (type $t))'),
    'exceptions':         ('refused', 'section 13', '(tag $t) ' + F + ' throw $t)'),
    'gc-types':           ('refused', 'functype', '(type (struct (field i32))) ' + F + ')'),
    'call-ref':           ('refused', 'opcode 0x14', '(type $t (func)) (elem declare func $g) (func $g) ' + F + ' ref.func $g call_ref $t)'),
    'memory64':           ('refused', 'limits flag 4', '(memory i64 1) ' + F + ')'),
    'table64':            ('refused', 'limits flag 4', '(table i64 1 funcref) ' + F + ')'),
    'custom-page-size':   ('refused', 'limits flag 8', '(memory 1 (pagesize 1)) ' + F + ')'),
    'wide-arithmetic':    ('refused', 'opcode 0xfc', F + ' (i64.mul_wide_u (i64.const 1) (i64.const 1)) drop drop)'),
    'second-memory-load': ('refused', 'index of a memory', '(memory 1) (memory $b 1) ' + F + ' (drop (i32.load $b (i32.const 0))))'),
    'second-memory-size': ('refused', 'memory.size memidx', '(memory 1) (memory $b 1) ' + F + ' (drop (memory.size $b)))'),
    'table-initializer':  ('refused', 'valtype 0x40', '(table 1 funcref (ref.null func)) ' + F + ')'),
    'segment-of-globals': ('refused', 'element expression', '(import "a" "b" (global funcref)) (table 1 funcref) (elem (table 0) (i32.const 0) funcref (global.get 0)) ' + F + ')'),
    'table-set':          ('embedder', '', '(table 1 funcref) ' + F + ' i32.const 0 ref.null func table.set 0)'),
    'memory-init':        ('embedder', '', '(memory 1) (data $d "abc") ' + F + ' i32.const 0 i32.const 0 i32.const 1 memory.init $d)'),
    'second-table':       ('embedder', '', '(type $t (func)) (table 1 funcref) (table $b 1 funcref) ' + F + ' i32.const 0 call_indirect $b (type $t))'),
    'imported-table':     ('embedder', '', '(type $t (func)) (import "a" "t" (table 1 funcref)) ' + F + ' i32.const 0 call_indirect (type $t))'),
    'private-table':      ('fine', '', '(type $t (func)) (table 1 funcref) (elem (i32.const 0) $g) (func $g) ' + F + ' i32.const 0 call_indirect (type $t))'),
    'fixed-width-simd':   ('fine', '', F + ' (drop (i8x16.swizzle (v128.const i64x2 0 0) (v128.const i64x2 0 0))))'),
    'extended-constants': ('fine', '', '(global i32 (i32.add (i32.const 1) (i32.const 1))) ' + F + ')'),
}


def sh(*cmd):
    p = subprocess.run([str(c) for c in cmd], cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    return p.returncode, p.stdout


def answer(name, module, tmp):
    wat, wasm, vec = (os.path.join(tmp, name + x) for x in ('.wat', '.wasm', '.txt'))
    with open(wat, 'w') as f:
        f.write('(module %s)' % module)
    with open(vec, 'w') as f:
        f.write('f||\n')
    rc, out = sh(WT, 'parse', wat, '-o', wasm)
    if rc == 0:
        rc, out = sh(WT, 'validate', '--features=all', wasm)
    if rc:
        return 'broken case', out
    d = os.path.join(tmp, name)
    rc, out = sh(sys.executable, '-m', 'wasm2lean', 'check', wasm, '-d', d, '-n', 'U')
    if rc == 1 and 'invalid or unsupported WebAssembly: ' in out and not os.path.exists(d):
        return 'refused', out
    ran = sh(RUN, wasm, vec)[1].strip()
    text = open(os.path.join(d, 'U.lean')).read()
    leaf = re.search(r'^    \.unsupported := by ', text, re.M)
    accepted = 'decode certificate: accepted by the kernel' in out and 'error' not in out
    if rc == 1 and accepted and leaf and 'NOT certified' in out and ran == 'unsupported':
        return 'partial', out
    if rc == 0 and accepted and not leaf and out.rstrip().endswith('RESULT: certified'):
        return {'unsupported': 'embedder'}.get(ran, 'fine' if ran.startswith('ok') else ran), out
    return 'exit %d, runs to %s' % (rc, ran), out


def main():
    doc = open(os.path.join(ROOT, 'docs', 'UNSUPPORTED.md')).read()
    bad = 0
    names = sys.argv[1:] or list(CASES)
    with tempfile.TemporaryDirectory() as tmp:
        for name in names:
            want, message, module = CASES[name]
            got, out = answer(name, module, tmp)
            ok = got == want and message in out and '`%s`' % name in doc
            print('%s  %-21s %s%s' % ('ok ' if ok else 'BAD', name, got, '' if '`%s`' % name in doc else ', not in docs/UNSUPPORTED.md'))
            if not ok:
                bad += 1
                print('     expected %s %s\n%s' % (want, message, out))
    print('unsupported features: %d cases, %d not as documented' % (len(names), bad))
    sys.exit(bad != 0)


if __name__ == '__main__':
    main()
