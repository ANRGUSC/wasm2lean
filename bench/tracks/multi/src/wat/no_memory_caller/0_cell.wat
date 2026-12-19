(module
  (memory 1)
  (func (export "set") (param i32 i64) (i64.store (i32.shl (local.get 0) (i32.const 3)) (local.get 1)))
  (func (export "get") (param i32) (result i64) (i64.load (i32.shl (local.get 0) (i32.const 3)))))
