(module
  (global $n (export "n") (mut i32) (i32.const 100))
  (func (export "bump") (param i32) (result i32)
    (global.set $n (i32.add (global.get $n) (local.get 0))) (global.get $n)))
