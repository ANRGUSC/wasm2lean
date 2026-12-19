(module
  (import "log" "put" (func $put (param i32)))
  (func $init (call $put (i32.const 66)) (call $put (i32.const 67)))
  (start $init))
