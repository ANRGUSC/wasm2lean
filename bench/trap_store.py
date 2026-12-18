#!/usr/bin/env python3
"""Regression: what a program wrote before it trapped is not rolled back.

  python3 bench/trap_store.py [--name RUN] [--no-refs]

Run after `npm ci` in tools and `lake build w2lspec w2lwasi` in lean.

Every case is a script on one live instance: invocations that trap, each followed by an
invocation of a *reader* on the same instance.  Checking that the trap happens is not
enough (a semantics that rolls the store back traps just as well); the reader is what
sees the difference.  The cases cover

  * writes of a callee, and of three nested callees with overlapping writes,
  * the caller's instructions after the call (they must not run),
  * a trap after a trap, a trap in a loop after some iterations, in a recursion,
    through `call_indirect` (wrong type, null entry, index out of bounds),
  * `memory.grow` before a trap, and accesses that are partly out of bounds
    (nothing may be written),
  * imported functions: one that returns between the writes and the trap, one that
    traps itself,
  * WASI: output written, memory written by the host (`fd_write`, `args_sizes_get`),
    then a trap or `proc_exit`, directly and in a callee; readers after the exit.

Each script runs on the reference semantics in both interpreters (direct style and
continuation-passing) and, unless `--no-refs`, under Node and under wasmtime; all four
must agree step by step.  Where a case states what must be read (the first case is the
one of issue #6: 7 and 9), that is checked too.

With `--name`, the outcomes are written to bench/results/RUN/trap_store.json.
"""
import argparse, json, os, sys, tempfile, time

ROOT = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, ROOT)
import live                                                          # noqa: E402

# (name, what the functions of `spectest` do, module, steps, expected outcomes or None)
CASES = []


def case(name, wat, steps, expect=None, host='zero'):
    CASES.append((name, host, wat, steps, expect))


def inv(f, *args):
    return ('invoke', 'M', f, list(args))


case('callee-writes', '''(module
  (memory 1)
  (global $g (mut i32) (i32.const 0))
  (func $inner
    (i32.store (i32.const 0) (i32.const 7))
    (global.set $g (i32.const 9))
    unreachable)
  (func (export "fail") (call $inner) (global.set $g (i32.const 42)))
  (func (export "read") (result i32 i32)
    (i32.load (i32.const 0)) (global.get $g)))''',
     [inv('read'), inv('fail'), inv('read')],
     ['instantiated', 'ok i32:0 i32:0', 'trap', 'ok i32:7 i32:9'])

case('three-levels-overlapping', '''(module
  (memory 1)
  (global $g1 (mut i32) (i32.const 0))
  (global $g2 (mut i64) (i64.const 0))
  (func $c (param i32)
    (i32.store (i32.const 8) (i32.const 3))
    (i32.store (i32.const 0) (i32.const 30))            ;; over what $a wrote
    (global.set $g2 (i64.const 222))
    (drop (i32.div_u (i32.const 1) (local.get 0)))      ;; traps for 0
    (i32.store (i32.const 8) (i32.const 33)))
  (func $b (param i32)
    (i32.store (i32.const 4) (i32.const 2))
    (global.set $g1 (i32.const 11))
    (call $c (local.get 0))
    (i32.store (i32.const 4) (i32.const 22))
    (global.set $g1 (i32.const 12)))
  (func (export "a") (param i32)
    (i32.store (i32.const 0) (i32.const 1))
    (call $b (local.get 0))
    (i32.store (i32.const 0) (i32.const 99))
    (global.set $g1 (i32.const 99)))
  (func (export "read") (result i32 i32 i32 i32 i64)
    (i32.load (i32.const 0)) (i32.load (i32.const 4)) (i32.load (i32.const 8))
    (global.get $g1) (global.get $g2)))''',
     [inv('read'), inv('a', 'i32:0'), inv('read'), inv('a', 'i32:1'), inv('read'), inv('a', 'i32:0'), inv('read')],
     ['instantiated', 'ok i32:0 i32:0 i32:0 i32:0 i64:0', 'trap', 'ok i32:30 i32:2 i32:3 i32:11 i64:222',
      'ok', 'ok i32:99 i32:22 i32:33 i32:99 i64:222', 'trap', 'ok i32:30 i32:2 i32:3 i32:11 i64:222'])

case('trap-after-trap', '''(module
  (memory 1)
  (func (export "f1") (i32.store (i32.const 0) (i32.const 5)) unreachable)
  (func (export "f2") (result i32)
    (i32.store (i32.const 4) (i32.add (i32.load (i32.const 0)) (i32.const 1)))
    (i32.load (i32.const 65533)))
  (func (export "f3") (result i32)
    (i32.store (i32.const 8) (i32.add (i32.load (i32.const 4)) (i32.const 1)))
    (i32.rem_s (i32.const 1) (i32.const 0)))
  (func (export "read") (result i32 i32 i32)
    (i32.load (i32.const 0)) (i32.load (i32.const 4)) (i32.load (i32.const 8))))''',
     [inv('f1'), inv('f2'), inv('f3'), inv('read')],
     ['instantiated', 'trap', 'trap', 'trap', 'ok i32:5 i32:6 i32:7'])

case('loop-some-iterations', '''(module
  (memory 1)
  (global $n (mut i32) (i32.const 0))
  (func (export "fill") (param $stop i32) (local $i i32)
    (loop $l
      (if (i32.eq (local.get $i) (local.get $stop)) (then unreachable))
      (i32.store (i32.mul (local.get $i) (i32.const 4)) (i32.add (local.get $i) (i32.const 100)))
      (global.set $n (i32.add (global.get $n) (i32.const 1)))
      (local.set $i (i32.add (local.get $i) (i32.const 1)))
      (br_if $l (i32.lt_u (local.get $i) (i32.const 8)))))
  (func (export "read") (param i32) (result i32 i32)
    (i32.load (i32.mul (local.get 0) (i32.const 4))) (global.get $n)))''',
     [inv('fill', 'i32:5'), inv('read', 'i32:4'), inv('read', 'i32:5'), inv('fill', 'i32:9'), inv('read', 'i32:7')],
     ['instantiated', 'trap', 'ok i32:104 i32:5', 'ok i32:0 i32:5', 'ok', 'ok i32:107 i32:13'])

IMPORT_WAT = '''(module
  (import "spectest" "print_i32" (func $print (param i32)))
  (memory 1)
  (global $g (mut i32) (i32.const 0))
  (func (export "work") (param i32)
    (i32.store (i32.const 0) (i32.const 7))
    (global.set $g (i32.const 9))
    (call $print (local.get 0))
    (global.set $g (i32.const 42))
    (i32.store (i32.const 4) (i32.const 8))
    (drop (i32.div_s (i32.const -2147483648) (local.get 0))))
  (func (export "read") (result i32 i32 i32)
    (i32.load (i32.const 0)) (i32.load (i32.const 4)) (global.get $g)))'''
case('import-returns-then-trap', IMPORT_WAT,
     [inv('work', 'i32:4294967295'), inv('read'), inv('work', 'i32:0'), inv('read'), inv('work', 'i32:2'), inv('read')],
     ['instantiated', 'trap', 'ok i32:7 i32:8 i32:42', 'trap', 'ok i32:7 i32:8 i32:42', 'ok', 'ok i32:7 i32:8 i32:42'])
case('import-traps', IMPORT_WAT,
     [inv('read'), inv('work', 'i32:2'), inv('read')],
     ['instantiated', 'ok i32:0 i32:0 i32:0', 'trap', 'ok i32:7 i32:0 i32:9'], host='trap')

case('call-indirect', '''(module
  (memory 1)
  (type $v (func))
  (table 4 funcref)
  (elem (i32.const 0) $ok $ret)
  (global $g (mut i32) (i32.const 0))
  (func $ok (global.set $g (i32.add (global.get $g) (i32.const 1))))
  (func $ret (result i32) (i32.const 5))
  (func (export "go") (param i32)
    (i32.store (i32.const 0) (i32.add (i32.load (i32.const 0)) (i32.const 10)))
    (call_indirect (type $v) (local.get 0))
    (i32.store (i32.const 4) (i32.add (i32.load (i32.const 4)) (i32.const 1))))
  (func (export "read") (result i32 i32 i32)
    (i32.load (i32.const 0)) (i32.load (i32.const 4)) (global.get $g)))''',
     [inv('go', 'i32:0'), inv('go', 'i32:1'), inv('go', 'i32:2'), inv('go', 'i32:9'), inv('read')],
     ['instantiated', 'ok', 'trap', 'trap', 'trap', 'ok i32:40 i32:1 i32:1'])

case('grow-then-trap', '''(module
  (memory 1 4)
  (func (export "grow") (param i32) (result i32)
    (drop (memory.grow (i32.const 1)))
    (i32.store (i32.const 65536) (i32.add (i32.load (i32.const 65536)) (i32.const 7)))
    (i32.div_u (i32.const 1) (local.get 0)))
  (func (export "read") (result i32 i32) (memory.size) (i32.load (i32.const 65536))))''',
     [inv('read'), inv('grow', 'i32:0'), inv('read'), inv('grow', 'i32:0'), inv('read'), inv('grow', 'i32:1'),
      inv('grow', 'i32:0'), inv('read')],
     ['instantiated', 'trap', 'trap', 'ok i32:2 i32:7', 'trap', 'ok i32:3 i32:14', 'ok i32:1', 'trap', 'ok i32:4 i32:28'])

case('partly-out-of-bounds', '''(module
  (memory 1)
  (func (export "prep") (i64.store (i32.const 0) (i64.const 0x0102030405060708)))
  (func (export "store64") (i64.store (i32.const 65532) (i64.const -1)))
  (func (export "fill") (memory.fill (i32.const 65530) (i32.const 255) (i32.const 7)))
  (func (export "copy") (memory.copy (i32.const 65530) (i32.const 0) (i32.const 7)))
  (func (export "read") (result i32 i32) (i32.load (i32.const 65528)) (i32.load (i32.const 65532))))''',
     [inv('prep'), inv('store64'), inv('read'), inv('fill'), inv('read'), inv('copy'), inv('read')],
     ['instantiated', 'ok', 'trap', 'ok i32:0 i32:0', 'trap', 'ok i32:0 i32:0', 'trap', 'ok i32:0 i32:0'])

case('recursion', '''(module
  (memory 1)
  (global $depth (mut i32) (i32.const 0))
  (func $rec (param i32)
    (i32.store (i32.mul (local.get 0) (i32.const 4)) (i32.add (local.get 0) (i32.const 50)))
    (global.set $depth (local.get 0))
    (if (i32.eqz (local.get 0)) (then unreachable))
    (call $rec (i32.sub (local.get 0) (i32.const 1)))
    (global.set $depth (i32.const 1000)))
  (func (export "go") (param i32) (call $rec (local.get 0)))
  (func (export "read") (param i32) (result i32 i32)
    (i32.load (i32.mul (local.get 0) (i32.const 4))) (global.get $depth)))''',
     [inv('go', 'i32:6'), inv('read', 'i32:6'), inv('read', 'i32:0'), inv('read', 'i32:7')],
     ['instantiated', 'trap', 'ok i32:56 i32:0', 'ok i32:50 i32:0', 'ok i32:0 i32:0'])

case('start-function-traps', '''(module
  (memory 1)
  (func $s (i32.store (i32.const 0) (i32.const 1)) unreachable)
  (start $s)
  (func (export "read") (result i32) (i32.load (i32.const 0))))''',
     [inv('read')], ['insttrap', 'noinstance'])

# ---- WASI: (name, module, arguments, readers, expected {status, stdout, then} or None)
WASI_CASES = []
WASI_HEAD = '''(module
  (import "wasi_snapshot_preview1" "fd_write" (func $fd_write (param i32 i32 i32 i32) (result i32)))
  (import "wasi_snapshot_preview1" "proc_exit" (func $exit (param i32)))
  (import "wasi_snapshot_preview1" "args_sizes_get" (func $sizes (param i32 i32) (result i32)))
  (memory (export "memory") 1)
  (data (i32.const 16) "before\\n")
  (global $g (mut i32) (i32.const 0))
  (func $say
    (i32.store (i32.const 0) (i32.const 16))
    (i32.store (i32.const 4) (i32.const 7))
    (drop (call $fd_write (i32.const 1) (i32.const 0) (i32.const 1) (i32.const 200))))
  (func (export "read") (result i32 i32 i32 i32)
    (i32.load (i32.const 100)) (i32.load (i32.const 104)) (global.get $g) (i32.load (i32.const 200)))
'''

WASI_CASES.append(('wasi-output-then-trap', WASI_HEAD + '''
  (func (export "_start")
    (call $say)
    (i32.store (i32.const 100) (i32.const 7))
    (global.set $g (i32.const 9))
    unreachable))''', [], ['read'],
    {'status': 'trap', 'stdout': 'before\n', 'then': ['ok i32:7 i32:0 i32:9 i32:7']}))

WASI_CASES.append(('wasi-output-then-exit', WASI_HEAD + '''
  (func (export "_start")
    (call $say)
    (i32.store (i32.const 100) (i32.const 11))
    (global.set $g (i32.const 3))
    (call $exit (i32.const 5))
    (global.set $g (i32.const 42))))''', [], ['read'],
    {'status': 'exit 5', 'stdout': 'before\n', 'then': ['ok i32:11 i32:0 i32:3 i32:7']}))

WASI_CASES.append(('wasi-exit-in-callee', WASI_HEAD + '''
  (func $b
    (i32.store (i32.const 104) (i32.const 2))
    (global.set $g (i32.const 8))
    (call $say)
    (call $exit (i32.const 2))
    (i32.store (i32.const 104) (i32.const 22)))
  (func $a
    (i32.store (i32.const 100) (i32.const 1))
    (call $b)
    (i32.store (i32.const 100) (i32.const 11)))
  (func (export "_start")
    (call $a)
    (global.set $g (i32.const 42))))''', [], ['read'],
    {'status': 'exit 2', 'stdout': 'before\n', 'then': ['ok i32:1 i32:2 i32:8 i32:7']}))

WASI_CASES.append(('wasi-host-write-then-callee-trap', WASI_HEAD + '''
  (func $deep (param i32)
    (i32.store (i32.const 104) (i32.load (i32.const 304)))
    (drop (i32.div_u (i32.const 1) (local.get 0))))
  (func (export "_start")
    (drop (call $sizes (i32.const 300) (i32.const 304)))
    (i32.store (i32.const 100) (i32.load (i32.const 300)))
    (call $say)
    (call $deep (i32.const 0))
    (global.set $g (i32.const 42))))''', ['a', 'bc'], ['read'],
    {'status': 'trap', 'stdout': 'before\n', 'then': ['ok i32:3 i32:10 i32:0 i32:7']}))

WASI_CASES.append(('wasi-readers-that-trap', WASI_HEAD + '''
  (func (export "bump")
    (global.set $g (i32.add (global.get $g) (i32.const 1)))
    (i32.store (i32.const 104) (i32.add (i32.load (i32.const 104)) (i32.const 10)))
    (call $say)
    unreachable)
  (func (export "_start")
    (i32.store (i32.const 100) (i32.const 1))
    unreachable))''', [], ['bump', 'read', 'bump', 'read'],
    {'status': 'trap', 'stdout': 'before\nbefore\n',
     'then': ['trap', 'ok i32:1 i32:10 i32:1 i32:7', 'trap', 'ok i32:1 i32:20 i32:2 i32:7']}))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--name', default=None)
    ap.add_argument('--no-refs', action='store_true', help='the two interpreters only')
    a = ap.parse_args()
    refs = [] if a.no_refs else [r for r in ('node', 'wasmtime') if live.have(r)]
    missing = [] if a.no_refs else [r for r in ('node', 'wasmtime') if r not in refs]
    rows, bad, steps = [], 0, 0
    t0 = time.time()
    with tempfile.TemporaryDirectory() as tmp:
        for name, host, wat, st, expect in CASES:
            work = os.path.join(tmp, name)
            os.makedirs(work)
            wasm = live.wat2wasm(wat, os.path.join(work, 'm.wasm'))
            script = {'host': host, 'steps': [('module', 'M', wasm)] + st}
            got = {'direct': live.run_model(script, work), 'cps': live.run_model(script, work, cps=True)}
            for r in refs:
                got[r] = live.run_ref(r, script, work)[0]
            ok = all(v == got['direct'] for v in got.values()) and (expect is None or got['direct'] == expect)
            bad += not ok
            steps += len(script['steps'])
            rows.append({'case': name, 'kind': 'instance', 'host': host, 'ok': ok, 'expected': expect, 'outcomes': got})
            print('%-4s %-34s %s' % ('ok' if ok else 'FAIL', name, ' | '.join(got['direct'])))
            if not ok:
                for k, v in got.items():
                    print('       %-9s %s' % (k, v))
                if expect is not None:
                    print('       %-9s %s' % ('expected', expect))
        for name, wat, args, thens, expect in WASI_CASES:
            work = os.path.join(tmp, name)
            os.makedirs(work)
            wasm = live.wat2wasm(wat, os.path.join(work, 'p.wasm'))
            got = {'direct': live.wasi_model(wasm, args, thens, work), 'cps': live.wasi_model(wasm, args, thens, work, cps=True),
                   'direct-strict': live.wasi_model(wasm, args, thens, work, strict=True)}
            for r in refs:
                got[r] = live.wasi_ref(r, wasm, args, thens, work)
            ok = all(v == got['direct'] for v in got.values()) and (expect is None or got['direct'] == expect)
            bad += not ok
            steps += 1 + len(thens)
            rows.append({'case': name, 'kind': 'wasi', 'ok': ok, 'expected': expect, 'outcomes': got})
            d = got['direct']
            print('%-4s %-34s %s, output %r, then %s' % ('ok' if ok else 'FAIL', name, d['status'], d['stdout'], ' | '.join(d['then'])))
            if not ok:
                for k, v in got.items():
                    print('       %-13s %s' % (k, v))
                if expect is not None:
                    print('       %-13s %s' % ('expected', expect))
    who = ['direct', 'cps'] + refs
    print('%d cases (%d instance, %d WASI), %d steps: %s' % (
        len(rows), len(CASES), len(WASI_CASES), steps,
        'all of %s agree and every stated expectation holds' % ', '.join(who) if not bad else '%d FAILED' % bad))
    if missing:
        print('not compared (not installed): ' + ', '.join(missing))
    if a.name:
        out = os.path.join(ROOT, 'results', a.name)
        os.makedirs(out, exist_ok=True)
        import subprocess
        rev = subprocess.run(['git', 'rev-parse', 'HEAD'], cwd=os.path.dirname(ROOT), capture_output=True, text=True).stdout.strip()
        json.dump({'run': a.name, 'commit': rev, 'compared': who, 'not_compared': missing, 'cases': len(rows), 'steps': steps,
                   'failed': bad, 'seconds': round(time.time() - t0, 1), 'rows': rows},
                  open(os.path.join(out, 'trap_store.json'), 'w'), indent=1)
    sys.exit(1 if bad or (missing and not a.no_refs and not refs) else 0)


if __name__ == '__main__':
    main()
