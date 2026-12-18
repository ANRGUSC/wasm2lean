(module
  (import "left" "go" (func $l (param i32) (result i32)))
  (import "right" "go" (func $r (param i32) (result i32)))
  (import "counter" "n" (global $n (mut i32)))
  (func (export "run") (param i32) (result i32) (local $a i32) (local $b i32)
    (local.set $a (call $l (local.get 0)))
    (local.set $b (call $r (local.get 0)))
    (i32.add (i32.add (local.get $a) (i32.mul (local.get $b) (i32.const 7))) (global.get $n))))
