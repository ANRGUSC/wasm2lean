(module
  (import "host" "mem" (memory 1))
  (import "host" "get" (func $get (param i32) (result i32)))
  (data (i32.const 6) "cc")
  (data (i32.const 65535) "z")
  (func (export "get") (param i32) (result i32) (call $get (local.get 0)))
  (func (export "word") (param i32) (result i32) (i32.load (local.get 0))))
