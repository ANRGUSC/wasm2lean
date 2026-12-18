(module
  (import "a" "call" (func $call (param i32) (result i32)))
  (func (export "call") (param i32) (result i32) (call $call (local.get 0)))
  (func (export "all") (result i32)
    (i32.add (i32.add (call $call (i32.const 0)) (i32.mul (call $call (i32.const 1)) (i32.const 100)))
             (i32.mul (call $call (i32.const 2)) (i32.const 10000)))))
