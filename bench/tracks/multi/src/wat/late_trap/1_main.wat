(module
  (import "bank" "withdraw" (func $w (param i32) (result i32)))
  (func (export "run") (param i32 i32) (result i32)
    (i32.add (i32.mul (call $w (local.get 0)) (i32.const 1000)) (call $w (local.get 1)))))
