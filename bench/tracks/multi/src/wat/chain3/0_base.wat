(module
  (global $calls (mut i32) (i32.const 0))
  (func (export "step") (param i32) (result i32)
    (global.set $calls (i32.add (global.get $calls) (i32.const 1)))
    (i32.add (i32.mul (local.get 0) (i32.const 3)) (global.get $calls)))
  (func (export "calls") (result i32) (global.get $calls)))
