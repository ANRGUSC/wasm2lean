(module
  (import "proxy" "f2" (func $f (param i32) (result i32)))
  (import "proxy" "mem2" (memory 1))
  (import "proxy" "g2" (global $g (mut i32)))
  (import "proxy" "own" (func $own (result i32)))
  (func (export "run") (param i32) (result i32)
    (global.set $g (i32.mul (global.get $g) (i32.const 10)))
    (i32.add (i32.add (call $f (local.get 0)) (call $own)) (i32.load8_u (i32.const 0)))))
