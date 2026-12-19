(module
  (global (export "count") (mut i32) (i32.const 0))
  (func (export "div") (param i32 i32) (result i32)
    (global.set 0 (i32.add (global.get 0) (i32.const 1)))
    (i32.div_s (local.get 0) (local.get 1)))
  (func (export "boom") (unreachable)))
