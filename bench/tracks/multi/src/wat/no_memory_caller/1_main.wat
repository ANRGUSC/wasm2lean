(module
  (import "cell" "set" (func $set (param i32 i64)))
  (import "cell" "get" (func $get (param i32) (result i64)))
  ;; Fibonacci numbers kept in the other instance's memory
  (func (export "fib") (param $n i32) (result i64) (local $i i32)
    (call $set (i32.const 0) (i64.const 0))
    (call $set (i32.const 1) (i64.const 1))
    (local.set $i (i32.const 2))
    (block $d (loop $l
      (br_if $d (i32.gt_u (local.get $i) (local.get $n)))
      (call $set (local.get $i) (i64.add (call $get (i32.sub (local.get $i) (i32.const 1))) (call $get (i32.sub (local.get $i) (i32.const 2)))))
      (local.set $i (i32.add (local.get $i) (i32.const 1)))
      (br $l)))
    (call $get (local.get $n))))
