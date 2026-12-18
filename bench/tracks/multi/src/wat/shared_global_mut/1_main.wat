(module
  (import "g" "acc" (global $acc (mut i64)))
  (import "g" "double" (func $double))
  (func (export "run") (param $n i32) (result i64)
    (block $d (loop $l
      (br_if $d (i32.eqz (local.get $n)))
      (call $double)
      (global.set $acc (i64.add (global.get $acc) (i64.const 1)))
      (local.set $n (i32.sub (local.get $n) (i32.const 1)))
      (br $l)))
    (global.get $acc)))
