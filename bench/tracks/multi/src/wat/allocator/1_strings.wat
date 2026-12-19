(module
  (import "alloc" "mem" (memory 1 8))
  (import "alloc" "alloc" (func $alloc (param i32) (result i32)))
  ;; a fresh string of n copies of byte c
  (func (export "repeat") (param $c i32) (param $n i32) (result i32) (local $p i32)
    (local.set $p (call $alloc (i32.add (local.get $n) (i32.const 1))))
    (memory.fill (local.get $p) (local.get $c) (local.get $n))
    (i32.store8 (i32.add (local.get $p) (local.get $n)) (i32.const 0))
    (local.get $p))
  (func (export "len") (param $p i32) (result i32) (local $n i32)
    (block $d (loop $l
      (br_if $d (i32.eqz (i32.load8_u (i32.add (local.get $p) (local.get $n)))))
      (local.set $n (i32.add (local.get $n) (i32.const 1)))
      (br $l)))
    (local.get $n)))
