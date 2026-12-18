(module
  (import "base" "step" (func $step (param i32) (result i32)))
  (func (export "two_steps") (param i32) (result i32) (call $step (call $step (local.get 0)))))
