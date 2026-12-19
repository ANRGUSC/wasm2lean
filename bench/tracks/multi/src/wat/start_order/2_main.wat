(module
  (import "log" "put" (func $put (param i32)))
  (import "log" "mem" (memory 1))
  (import "log" "n" (global $n (mut i32)))
  (func $init (call $put (i32.const 68)))
  (start $init)
  (func (export "count") (result i32) (global.get $n))
  (func (export "at") (param i32) (result i32) (i32.load8_u (local.get 0)))
  (func (export "word") (result i32) (i32.load (i32.const 0))))
