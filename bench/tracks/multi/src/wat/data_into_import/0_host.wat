(module
  (memory (export "mem") 1)
  (data (i32.const 0) "aaaaaaaaaaaaaaaa")
  (func (export "get") (param i32) (result i32) (i32.load8_u (local.get 0))))
