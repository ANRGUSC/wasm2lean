(module
  (global $g (mut i32) (i32.const 1))
  (func (export "next") (result i32) (global.set $g (i32.add (global.get $g) (i32.const 5))) (global.get $g)))
