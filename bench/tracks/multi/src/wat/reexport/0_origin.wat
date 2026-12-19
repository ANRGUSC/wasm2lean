(module
  (memory (export "mem") 1)
  (global (export "g") (mut i32) (i32.const 5))
  (func (export "f") (param i32) (result i32) (i32.add (local.get 0) (global.get 0)))
  (data (i32.const 0) "\2a"))
