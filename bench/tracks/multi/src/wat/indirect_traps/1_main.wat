(module
  (import "a" "tab" (table 4 funcref))
  (type $v_i (func (result i32)))
  (type $i_i (func (param i32) (result i32)))
  (func (export "nullary") (param i32) (result i32) (call_indirect (type $v_i) (local.get 0)))
  (func (export "unary") (param i32) (result i32) (call_indirect (type $i_i) (i32.const 9) (local.get 0))))
