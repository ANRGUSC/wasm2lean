(module
  (import "div" "div" (func $div (param i32 i32) (result i32)))
  (import "div" "boom" (func $boom))
  (import "div" "count" (global $count (mut i32)))
  (func (export "run") (param i32 i32) (result i32)
    (i32.add (call $div (local.get 0) (local.get 1)) (i32.mul (global.get $count) (i32.const 100))))
  (func (export "maybe") (param i32) (result i32)
    (if (local.get 0) (then (call $boom)))
    (i32.const 5)))
