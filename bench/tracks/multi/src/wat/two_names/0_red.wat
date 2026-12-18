(module
  (global $g (mut i32) (i32.const 1))
  (func (export "next") (result i32) (global.set $g (i32.mul (global.get $g) (i32.const 3))) (global.get $g)))
