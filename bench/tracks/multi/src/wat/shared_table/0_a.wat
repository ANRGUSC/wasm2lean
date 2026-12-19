(module
  (type $ii (func (param i32) (result i32)))
  (table (export "tab") 8 funcref)
  (func $neg (param i32) (result i32) (i32.sub (i32.const 0) (local.get 0)))
  (func $inc (param i32) (result i32) (i32.add (local.get 0) (i32.const 1)))
  (elem (i32.const 0) $neg $inc)
  ;; apply entry `i` of the table, whoever put it there
  (func (export "apply") (param $i i32) (param $x i32) (result i32)
    (call_indirect (type $ii) (local.get $x) (local.get $i))))
