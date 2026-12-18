(module
  (table (export "tab") 4 funcref)
  (func $one (result i32) (i32.const 1))
  (func $id (param i32) (result i32) (local.get 0))
  (func $wide (param i64) (result i64) (local.get 0))
  (elem (i32.const 0) $one $id $wide))
