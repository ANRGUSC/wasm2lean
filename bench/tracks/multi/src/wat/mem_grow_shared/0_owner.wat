(module
  (memory (export "mem") 1 4)
  (func (export "pages") (result i32) (memory.size))
  (func (export "peek") (param i32) (result i32) (i32.load (local.get 0))))
