(module
  (type $op (func (param i32 i32) (result i32)))
  (table (export "ops") 8 funcref)
  (global $used (export "used") (mut i32) (i32.const 0))
  (func (export "dispatch") (param $op i32) (param $a i32) (param $b i32) (result i32)
    (global.set $used (i32.add (global.get $used) (i32.const 1)))
    (call_indirect (type $op) (local.get $a) (local.get $b) (local.get $op))))
