(module
  (type $v (func (result i32)))
  (table (export "tab") 3 funcref)
  (func $old0 (result i32) (i32.const 10))
  (func $old1 (result i32) (i32.const 11))
  (elem (i32.const 0) $old0 $old1)
  (func (export "call") (param i32) (result i32) (call_indirect (type $v) (local.get 0))))
