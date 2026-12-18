(module
  (import "mid" "two_steps" (func $two (param i32) (result i32)))
  (import "base" "step" (func $step (param i32) (result i32)))
  (import "base" "calls" (func $calls (result i32)))
  (func (export "run") (param i32) (result i32)
    (i32.add (call $two (call $step (local.get 0))) (i32.mul (call $calls) (i32.const 1000)))))
