(module
  (import "stack" "pop" (func $pop (result i32)))
  (import "stack" "depth" (func $depth (result i32)))
  (import "producer" "produce" (func $produce (param i32)))
  (memory 1)
  ;; pop k of n produced values into this module's own memory, return a checksum
  (func (export "run") (param $n i32) (param $k i32) (result i32) (local $i i32) (local $s i32)
    (call $produce (local.get $n))
    (block $d (loop $l
      (br_if $d (i32.ge_u (local.get $i) (local.get $k)))
      (i32.store8 (local.get $i) (call $pop))
      (local.set $s (i32.add (i32.mul (local.get $s) (i32.const 10)) (i32.load8_u (local.get $i))))
      (local.set $i (i32.add (local.get $i) (i32.const 1)))
      (br $l)))
    (i32.add (local.get $s) (i32.mul (call $depth) (i32.const 1000000)))))
