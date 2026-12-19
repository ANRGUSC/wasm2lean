(module
  (import "math" "add" (func $add (param i32 i32) (result i32)))
  (import "math" "mul" (func $mul (param i32 i32) (result i32)))
  ;; a*x + b through the other module
  (func (export "affine") (param $a i32) (param $x i32) (param $b i32) (result i32)
    (call $add (call $mul (local.get $a) (local.get $x)) (local.get $b)))
  (func (export "square_sum") (param $n i32) (result i32) (local $i i32) (local $s i32)
    (block $done (loop $l
      (br_if $done (i32.ge_u (local.get $i) (local.get $n)))
      (local.set $s (call $add (local.get $s) (call $mul (local.get $i) (local.get $i))))
      (local.set $i (i32.add (local.get $i) (i32.const 1)))
      (br $l)))
    (local.get $s)))
