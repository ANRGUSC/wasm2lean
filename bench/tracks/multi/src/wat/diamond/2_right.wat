(module
  (import "counter" "n" (global $n (mut i32)))
  (func (export "go") (param i32) (result i32)
    (global.set $n (i32.xor (global.get $n) (local.get 0))) (global.get $n)))
