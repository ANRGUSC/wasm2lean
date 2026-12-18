(module
  (import "a" "x" (global $ax (mut i32)))
  (import "c" "x" (global $cx (mut i32)))
  (import "c" "plus" (func $plus (param i32)))
  (func (export "run") (param i32) (result i32)
    (call $plus (local.get 0))
    (global.set $cx (i32.add (global.get $cx) (i32.const 1)))
    (i32.add (global.get $ax) (i32.mul (global.get $cx) (i32.const 1000)))))
