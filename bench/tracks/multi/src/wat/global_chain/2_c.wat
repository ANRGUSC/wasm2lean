(module
  (import "b" "x" (global $x (mut i32)))
  (import "b" "twice" (func $twice))
  (export "x" (global $x))
  (func (export "plus") (param i32) (global.set $x (i32.add (global.get $x) (local.get 0))) (call $twice)))
