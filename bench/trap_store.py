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
    then a trap or `proc_exit`, directly and in a callee; readers after the exit;
    on both WASI models (`WasiFull.host` and, with `--base`, `Wasi.host`).

Each script runs on the reference semantics in both interpreters (direct style and
continuation-passing) and, unless `--no-refs`, under Node and under wasmtime; all four
must agree step by step.  Where a case states what must be read (the first case is the
one of issue #6: 7 and 9), that is checked too.

Programs of several instances (the linking semantics, `Wasm2Lean.Link`) get the same
treatment; the runtimes keep the same live instances for the whole script:

  * a memory and a mutable global shared by instances, written by the importer before
    it traps, read through the owner;
  * A calls B calls C with writes at every level, into a shared memory at overlapping
    addresses, into a shared global and into state of their own, so that a store
    restored from an older copy shows;
  * calls through a shared table into another instance, which calls back into the first
    (reentrancy), with the trap in the callback or after it; wrong type, null entry;
  * a start function that traps after writing into a memory and a global it imports,
    and an instantiation that fails at its second data segment: both inspected through
    the surviving owner, and a function the dead instance left in a shared table is
    still called;
  * WASI programs of two instances: output and writes of both before a trap or
    `proc_exit` in either.

Every single-instance case above also runs on the linking semantics, where `spectest`
is a module like the others (columns `link`, `link-cps`).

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

# ---- several instances: (name, host, [(NAME, module, registered as)], steps, expected)
LINK_CASES = []


def lcase(name, mods, steps, expect=None, host='zero'):
    LINK_CASES.append((name, host, mods, steps, expect))


def on(inst, f, *args):
    return ('invoke', inst, f, list(args))


OWNER = '''(module
  (memory (export "mem") 1)
  (global (export "g") (mut i32) (i32.const 0))
  (func (export "read") (result i32 i32 i32)
    (i32.load (i32.const 0)) (i32.load (i32.const 4)) (global.get 0)))'''

lcase('shared-memory-and-global', [
    ('A', OWNER, 'A'),
    ('B', '''(module
  (import "A" "mem" (memory 1))
  (import "A" "g" (global $g (mut i32)))
  (func (export "fail")
    (i32.store (i32.const 0) (i32.const 7))
    (global.set $g (i32.const 9))
    unreachable)
  (func (export "set") (param i32)
    (i32.store (i32.const 0) (local.get 0))
    (global.set $g (local.get 0))))''', 'B'),
    ('U', '''(module
  (import "B" "set" (func $set (param i32)))
  (import "A" "mem" (memory 1))
  (func (export "set_then_trap") (param i32)
    (i32.store (i32.const 4) (i32.const 44))
    (call $set (local.get 0))
    ;; reads what the callee wrote into the shared memory
    (i32.store (i32.const 4) (i32.add (i32.load (i32.const 0)) (i32.const 1)))
    unreachable))''', None)],
    [on('A', 'read'), on('B', 'fail'), on('A', 'read'), ('get', 'A', 'g'),
     on('B', 'set', 'i32:3'), on('A', 'read'), on('B', 'fail'), on('A', 'read'),
     on('U', 'set_then_trap', 'i32:50'), on('A', 'read'), ('get', 'A', 'g')],
    ['instantiated'] * 3 +
    ['ok i32:0 i32:0 i32:0', 'trap', 'ok i32:7 i32:0 i32:9', 'ok i32:9',
     'ok', 'ok i32:3 i32:0 i32:3', 'trap', 'ok i32:7 i32:0 i32:9',
     'trap', 'ok i32:50 i32:51 i32:50', 'ok i32:50'])

lcase('chain-three-levels-overlapping', [
    ('M', '''(module
  (memory (export "mem") 1)
  (global (export "g") (mut i32) (i32.const 0))
  (func (export "read") (result i32 i32 i32 i32)
    (i32.load (i32.const 0)) (i32.load (i32.const 4)) (i32.load (i32.const 8)) (global.get 0)))''', 'M'),
    ('C', '''(module
  (import "M" "mem" (memory 1))
  (import "M" "g" (global $g (mut i32)))
  (global $own (export "own") (mut i32) (i32.const 0))
  (func (export "c") (param i32)
    (i32.store (i32.const 8) (i32.const 3))
    (i32.store (i32.const 0) (i32.const 30))            ;; over what B wrote
    (global.set $g (i32.const 300))                     ;; over what A wrote
    (global.set $own (i32.const 33))
    (drop (i32.div_u (i32.const 1) (local.get 0)))      ;; traps for 0
    (i32.store (i32.const 8) (i32.const 333))
    (global.set $own (i32.const 3333))))''', 'C'),
    ('B', '''(module
  (import "C" "c" (func $c (param i32)))
  (import "M" "mem" (memory 1))
  (global $own (export "own") (mut i32) (i32.const 0))
  (func (export "b") (param i32)
    (i32.store (i32.const 4) (i32.const 2))
    (i32.store (i32.const 0) (i32.const 20))
    (global.set $own (i32.const 22))
    (call $c (local.get 0))
    (i32.store (i32.const 4) (i32.const 222))
    (global.set $own (i32.const 2222))))''', 'B'),
    ('A', '''(module
  (import "B" "b" (func $b (param i32)))
  (import "M" "g" (global $g (mut i32)))
  (memory (export "mem") 1)                             ;; a memory of its own
  (func (export "a") (param i32)
    (i32.store (i32.const 0) (i32.const 1))
    (global.set $g (i32.const 100))
    (call $b (local.get 0))
    (i32.store (i32.const 0) (i32.const 11))
    (global.set $g (i32.const 111)))
  (func (export "read") (result i32) (i32.load (i32.const 0))))''', None)],
    [on('A', 'a', 'i32:0'), on('M', 'read'), ('get', 'C', 'own'), ('get', 'B', 'own'), on('A', 'read'),
     on('A', 'a', 'i32:1'), on('M', 'read'), ('get', 'C', 'own'), ('get', 'B', 'own'), on('A', 'read'),
     on('A', 'a', 'i32:0'), on('M', 'read'), ('get', 'C', 'own'), ('get', 'B', 'own'), on('A', 'read')],
    ['instantiated'] * 4 +
    ['trap', 'ok i32:30 i32:2 i32:3 i32:300', 'ok i32:33', 'ok i32:22', 'ok i32:1',
     'ok', 'ok i32:30 i32:222 i32:333 i32:111', 'ok i32:3333', 'ok i32:2222', 'ok i32:11',
     'trap', 'ok i32:30 i32:2 i32:3 i32:300', 'ok i32:33', 'ok i32:22', 'ok i32:1'])

lcase('indirect-and-reentrant', [
    ('A', '''(module
  (type $v (func))
  (type $iv (func (param i32)))
  (memory (export "mem") 1)
  (table (export "tab") 4 funcref)
  (global $g (mut i32) (i32.const 0))
  (func (export "poke") (param i32)
    (i32.store (i32.const 0) (local.get 0))
    (global.set $g (i32.add (global.get $g) (i32.const 1))))
  (func (export "poke_trap")
    (i32.store (i32.const 0) (i32.const 77))
    (global.set $g (i32.add (global.get $g) (i32.const 1)))
    unreachable)
  (func (export "go") (param i32)
    (i32.store (i32.const 0) (i32.const 1))
    (i32.store (i32.const 4) (i32.const 1))
    (call_indirect (type $v) (local.get 0))             ;; into B, which calls back into this instance
    (i32.store (i32.const 4) (i32.const 99)))
  (func (export "go_wrong_type")
    (i32.store (i32.const 8) (i32.add (i32.load (i32.const 8)) (i32.const 8)))
    (call_indirect (type $iv) (i32.const 5) (i32.const 0))
    (i32.store (i32.const 8) (i32.const 9)))
  (func (export "read") (result i32 i32 i32 i32)
    (i32.load (i32.const 0)) (i32.load (i32.const 4)) (i32.load (i32.const 8)) (global.get $g)))''', 'A'),
    ('B', '''(module
  (import "A" "tab" (table 4 funcref))
  (import "A" "poke" (func $poke (param i32)))
  (import "A" "poke_trap" (func $poke_trap))
  (global $own (export "own") (mut i32) (i32.const 0))
  (elem (i32.const 0) $ok $trap_after $cb_traps)
  (func $ok (global.set $own (i32.const 1)) (call $poke (i32.const 5)) (global.set $own (i32.const 2)))
  (func $trap_after
    (global.set $own (i32.const 3)) (call $poke (i32.const 6)) (global.set $own (i32.const 4)) unreachable)
  (func $cb_traps (global.set $own (i32.const 5)) (call $poke_trap) (global.set $own (i32.const 6))))''', None)],
    [on('A', 'go', 'i32:0'), on('A', 'read'), ('get', 'B', 'own'),
     on('A', 'go', 'i32:1'), on('A', 'read'), ('get', 'B', 'own'),
     on('A', 'go', 'i32:2'), on('A', 'read'), ('get', 'B', 'own'),
     on('A', 'go', 'i32:3'), on('A', 'read'),
     on('A', 'go_wrong_type'), on('A', 'read'),
     on('A', 'go', 'i32:7'), on('A', 'read'), ('get', 'B', 'own')],
    ['instantiated'] * 2 +
    ['ok', 'ok i32:5 i32:99 i32:0 i32:1', 'ok i32:2',
     'trap', 'ok i32:6 i32:1 i32:0 i32:2', 'ok i32:4',        # the callback's 6, not the caller's 1
     'trap', 'ok i32:77 i32:1 i32:0 i32:3', 'ok i32:5',
     'trap', 'ok i32:1 i32:1 i32:0 i32:3',
     'trap', 'ok i32:1 i32:1 i32:8 i32:3',
     'trap', 'ok i32:1 i32:1 i32:8 i32:3', 'ok i32:5'])

START_OWNER = '''(module
  (type $ri (func (result i32)))
  (memory (export "mem") 1)
  (global (export "g") (mut i32) (i32.const 0))
  (table (export "tab") 2 funcref)
  (func (export "read") (result i32 i32 i32)
    (i32.load (i32.const 0)) (i32.load (i32.const 16)) (global.get 0))
  (func (export "call0") (result i32) (call_indirect (type $ri) (i32.const 0))))'''

lcase('start-function-traps-owner-survives', [
    ('A', START_OWNER, 'A'),
    ('S', '''(module
  (import "A" "mem" (memory 1))
  (import "A" "g" (global $g (mut i32)))
  (import "A" "tab" (table 2 funcref))
  (data (i32.const 16) "\\2a\\00\\00\\00")
  (elem (i32.const 0) $f)
  (func $f (result i32) (i32.add (i32.load (i32.const 0)) (i32.const 116)))
  (func $s
    (i32.store (i32.const 0) (i32.const 7))
    (global.set $g (i32.const 9))
    unreachable)
  (start $s))''', None)],
    [on('A', 'read'), ('get', 'A', 'g'), on('A', 'call0'), on('S', 'anything')],
    ['instantiated', 'insttrap', 'ok i32:7 i32:42 i32:9', 'ok i32:9', 'ok i32:123', 'noinstance'])

lcase('second-data-segment-does-not-fit', [
    ('A', START_OWNER, 'A'),
    ('D', '''(module
  (import "A" "mem" (memory 1))
  (import "A" "g" (global $g (mut i32)))
  (data (i32.const 0) "\\05\\00\\00\\00")
  (data (i32.const 65534) "\\01\\02\\03\\04")
  (func $s (global.set $g (i32.const 1)))
  (start $s))''', None)],
    [on('A', 'read'), ('get', 'A', 'g')],
    ['instantiated', 'insttrap', 'ok i32:5 i32:0 i32:0', 'ok i32:0'])

lcase('imported-host-function-traps-in-callee', [
    ('A', OWNER, 'A'),
    ('B', '''(module
  (import "spectest" "print_i32" (func $print (param i32)))
  (import "A" "mem" (memory 1))
  (import "A" "g" (global $g (mut i32)))
  (func (export "work") (param i32)
    (i32.store (i32.const 0) (i32.const 7))
    (global.set $g (i32.const 9))
    (call $print (local.get 0))
    (global.set $g (i32.const 42))))''', 'B'),
    ('C', '''(module
  (import "B" "work" (func $work (param i32)))
  (import "A" "mem" (memory 1))
  (func (export "go")
    (i32.store (i32.const 4) (i32.const 4))
    (call $work (i32.const 1))
    (i32.store (i32.const 4) (i32.const 5))))''', None)],
    [on('C', 'go'), on('A', 'read')],
    ['instantiated'] * 3 + ['trap', 'ok i32:7 i32:4 i32:9'], host='trap')

# ---- WASI programs of two instances: (name, [(NAME, module)], arguments, readers, expected)
WASI_LINK_CASES = []
WASI_LIB = '''(module
  (import "wasi_snapshot_preview1" "fd_write" (func $fd_write (param i32 i32 i32 i32) (result i32)))
  (import "wasi_snapshot_preview1" "proc_exit" (func $exit (param i32)))
  (memory (export "memory") 1)
  (data (i32.const 32) "lib\\n")
  (data (i32.const 48) "app\\n")
  (global $count (export "count") (mut i32) (i32.const 0))
  (func (export "say_lib")
    (i32.store (i32.const 0) (i32.const 32))
    (i32.store (i32.const 4) (i32.const 4))
    (drop (call $fd_write (i32.const 1) (i32.const 0) (i32.const 1) (i32.const 20)))
    (global.set $count (i32.add (global.get $count) (i32.const 1))))
  (func (export "die") (param i32)
    (i32.store (i32.const 104) (i32.const 5))
    (global.set $count (i32.add (global.get $count) (i32.const 100)))
    (if (local.get 0) (then (call $exit (local.get 0))) (else unreachable))
    (i32.store (i32.const 104) (i32.const 6)))
  (func (export "read") (result i32 i32 i32 i32)
    (i32.load (i32.const 100)) (i32.load (i32.const 104)) (global.get $count) (i32.load (i32.const 20))))'''


def wasi_app(stop):
    return '''(module
  (import "wasi_snapshot_preview1" "fd_write" (func $fd_write (param i32 i32 i32 i32) (result i32)))
  (import "wasi_snapshot_preview1" "proc_exit" (func $exit (param i32)))
  (import "lib" "memory" (memory 1))
  (import "lib" "say_lib" (func $say_lib))
  (import "lib" "die" (func $die (param i32)))
  (import "lib" "count" (global $count (mut i32)))
  (export "memory" (memory 0))
  (func (export "_start")
    (i32.store (i32.const 100) (i32.const 1))
    (call $say_lib)
    (i32.store (i32.const 0) (i32.const 48))
    (i32.store (i32.const 4) (i32.const 4))
    (drop (call $fd_write (i32.const 1) (i32.const 0) (i32.const 1) (i32.const 20)))
    (i32.store (i32.const 100) (i32.const 2))
    (global.set $count (i32.add (global.get $count) (i32.const 10)))
    %s
    (i32.store (i32.const 100) (i32.const 3))))''' % stop


# The outside refuses a call: the pointer to the io vectors is not in the memory.  Node
# answers with an error number and the program goes on; wasmtime traps.  The model does
# either (lenient, strict); the trap of the strict host must keep what the caller wrote.
WASI_APP_BAD_POINTER = '''(module
  (import "wasi_snapshot_preview1" "fd_write" (func $fd_write (param i32 i32 i32 i32) (result i32)))
  (import "wasi_snapshot_preview1" "proc_exit" (func $exit (param i32)))
  (import "lib" "memory" (memory 1))
  (import "lib" "say_lib" (func $say_lib))
  (import "lib" "count" (global $count (mut i32)))
  (export "memory" (memory 0))
  (func (export "_start")
    (i32.store (i32.const 100) (i32.const 1))
    (global.set $count (i32.add (global.get $count) (i32.const 10)))
    (call $say_lib)
    (drop (call $fd_write (i32.const 1) (i32.const 0xFFFFFFF0) (i32.const 1) (i32.const 20)))
    (i32.store (i32.const 100) (i32.const 2))
    (call $exit (i32.const 7))))'''

for _name, _stop, _status, _read in (
        ('wasi-two-instances-app-exits', '(call $exit (i32.const 3))', 'exit 3', 'ok i32:2 i32:0 i32:11 i32:4'),
        ('wasi-two-instances-app-traps', 'unreachable', 'trap', 'ok i32:2 i32:0 i32:11 i32:4'),
        ('wasi-two-instances-library-exits', '(call $die (i32.const 4))', 'exit 4', 'ok i32:2 i32:5 i32:111 i32:4'),
        ('wasi-two-instances-library-traps', '(call $die (i32.const 0))', 'trap', 'ok i32:2 i32:5 i32:111 i32:4')):
    WASI_LINK_CASES.append((_name, [('lib', WASI_LIB), ('app', wasi_app(_stop))], [], ['lib:read', 'lib:say_lib', 'lib:read'],
                            {'status': _status, 'stdout': 'lib\napp\nlib\n',
                             'then': [_read, 'ok', _read.replace('i32:11 ', 'i32:12 ').replace('i32:111 ', 'i32:112 ')]}))

WASI_LINK_CASES.append(('wasi-two-instances-outside-refuses', [('lib', WASI_LIB), ('app', WASI_APP_BAD_POINTER)], [],
                        ['lib:read', 'lib:say_lib', 'lib:read'],
                        {'status': 'exit 7', 'stdout': 'lib\nlib\n',
                         'then': ['ok i32:2 i32:0 i32:11 i32:4', 'ok', 'ok i32:2 i32:0 i32:12 i32:4']},
                        {'status': 'trap', 'stdout': 'lib\nlib\n',           # the strict host and wasmtime
                         'then': ['ok i32:1 i32:0 i32:11 i32:4', 'ok', 'ok i32:1 i32:0 i32:12 i32:4']}))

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


# `poll_oneoff` has no semantics in the model of 34 functions: this case runs on the full one only
FULL_ONLY = {'wasi-poll-then-callee-trap'}
WASI_CASES.append(('wasi-poll-then-callee-trap', '''(module
  (import "wasi_snapshot_preview1" "poll_oneoff" (func $poll (param i32 i32 i32 i32) (result i32)))
  (memory (export "memory") 1)
  (global $g (mut i32) (i32.const 0))
  (func $wait
    (i64.store (i32.const 0) (i64.const 77))            ;; what the event gives back
    (i32.store8 (i32.const 8) (i32.const 0))            ;; a clock
    (i32.store (i32.const 16) (i32.const 1))            ;; the monotonic one
    (i64.store (i32.const 24) (i64.const 1000000))      ;; in a millisecond
    (global.set $g (call $poll (i32.const 0) (i32.const 64) (i32.const 1) (i32.const 128)))
    (i32.store (i32.const 132) (i32.const 5))
    unreachable)
  (func (export "_start") (call $wait) (global.set $g (i32.const 42)))
  (func (export "read") (result i32 i32 i32 i32 i32)
    (i32.load (i32.const 64)) (i32.load16_u (i32.const 72)) (i32.load (i32.const 128)) (i32.load (i32.const 132))
    (global.get $g)))''', [], ['read'],
    {'status': 'trap', 'stdout': '', 'then': ['ok i32:77 i32:0 i32:1 i32:5 i32:0']}))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--name', default=None)
    ap.add_argument('--no-refs', action='store_true', help='the two interpreters only')
    a = ap.parse_args()
    refs = [] if a.no_refs else [r for r in ('node', 'wasmtime') if live.have(r)]
    link = live.have_link()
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
            if link:
                got['link'] = live.run_model(script, work, link=True)
                got['link-cps'] = live.run_model(script, work, cps=True, link=True)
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
        for name, host, mods, st, expect in (LINK_CASES if link else []):
            work = os.path.join(tmp, name)
            os.makedirs(work)
            script = {'host': host, 'steps': [('module', n, live.wat2wasm(wat, os.path.join(work, n + '.wasm')), reg)
                                              for n, wat, reg in mods] + st}
            got = {'link': live.run_model(script, work, link=True), 'link-cps': live.run_model(script, work, cps=True, link=True)}
            for r in refs:
                got[r] = live.run_ref(r, script, work)[0]
            ok = all(v == got['link'] for v in got.values()) and (expect is None or got['link'] == expect)
            bad += not ok
            steps += len(script['steps'])
            rows.append({'case': name, 'kind': 'instances', 'host': host, 'ok': ok, 'expected': expect, 'outcomes': got})
            print('%-4s %-34s %s' % ('ok' if ok else 'FAIL', name, ' | '.join(got['link'][len(mods):])))
            if not ok:
                for k, v in got.items():
                    print('       %-9s %s' % (k, v))
                if expect is not None:
                    print('       %-9s %s' % ('expected', expect))
        for name, mods, args, thens, expect, *strict_expect in (WASI_LINK_CASES if link else []):
            work = os.path.join(tmp, name)
            os.makedirs(work)
            files = [(n, live.wat2wasm(wat, os.path.join(work, n + '.wasm'))) for n, wat in mods]
            got = {'link': live.wasi_link_model(files, args, thens, work),
                   'link-cps': live.wasi_link_model(files, args, thens, work, cps=True),
                   'link-base': live.wasi_link_model(files, args, thens, work, base=True),
                   'link-strict': live.wasi_link_model(files, args, thens, work, strict=True)}
            for r in refs:
                got[r] = live.wasi_link_ref(r, files, args, thens, work)
            if strict_expect:
                # the two reference runtimes differ here: lenient model = Node, strict model = wasmtime
                ok = all(got[k] == expect for k in ('link', 'link-cps', 'link-base', 'node') if k in got) and \
                    all(got[k] == strict_expect[0] for k in ('link-strict', 'wasmtime') if k in got)
            else:
                ok = all(v == got['link'] for v in got.values()) and (expect is None or got['link'] == expect)
            bad += not ok
            steps += 1 + len(thens)
            rows.append({'case': name, 'kind': 'wasi instances', 'ok': ok, 'expected': expect,
                         'expected_strict': strict_expect[0] if strict_expect else None, 'outcomes': got})
            d = got['link']
            print('%-4s %-34s %s, output %r, then %s' % ('ok' if ok else 'FAIL', name, d['status'], d['stdout'], ' | '.join(d['then'])))
            if not ok:
                for k, v in got.items():
                    print('       %-13s %s' % (k, v))
                if expect is not None:
                    print('       %-13s %s' % ('expected', expect))
        for name, wat, args, thens, expect in WASI_CASES:
            work = os.path.join(tmp, name)
            os.makedirs(work)
            wasm = live.wat2wasm(wat, os.path.join(work, 'p.wasm'))
            got = {'direct': live.wasi_model(wasm, args, thens, work), 'cps': live.wasi_model(wasm, args, thens, work, cps=True),
                   'direct-strict': live.wasi_model(wasm, args, thens, work, strict=True)}
            if name not in FULL_ONLY:           # the model that the theorems about commands name
                got['base'] = live.wasi_model(wasm, args, thens, work, base=True)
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
    who = ['direct', 'cps'] + (['link', 'link-cps'] if link else []) + refs
    print('%d cases (%d of one instance, %d of several, %d WASI, %d WASI of several), %d steps: %s' % (
        len(rows), len(CASES), len(LINK_CASES) if link else 0, len(WASI_CASES), len(WASI_LINK_CASES) if link else 0, steps,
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
