(module
  (memory (export "mem") 1)
  (global $n (export "n") (mut i32) (i32.const 0))
  (func $put (export "put") (param i32)
    (i32.store8 (global.get $n) (local.get 0))
    (global.set $n (i32.add (global.get $n) (i32.const 1))))
  (func $init (call $put (i32.const 65)))
  (start $init))
