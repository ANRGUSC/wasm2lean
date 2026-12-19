(module
  (import "red" "next" (func $r (result i32)))
  (import "blue" "next" (func $b (result i32)))
  (func (export "run") (param $n i32) (result i32) (local $s i32)
    (block $d (loop $l
      (br_if $d (i32.eqz (local.get $n)))
      (local.set $s (i32.add (i32.mul (local.get $s) (i32.const 2)) (i32.sub (call $r) (call $b))))
      (local.set $n (i32.sub (local.get $n) (i32.const 1)))
      (br $l)))
    (local.get $s)))
