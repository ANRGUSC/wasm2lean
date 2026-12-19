(module
  (import "core" "dispatch" (func $dispatch (param i32 i32 i32) (result i32)))
  (import "core" "used" (global $used (mut i32)))
  (func (export "op") (param i32 i32 i32) (result i32) (call $dispatch (local.get 0) (local.get 1) (local.get 2)))
  (func (export "used_after") (param i32 i32 i32) (result i32)
    (drop (call $dispatch (local.get 0) (local.get 1) (local.get 2))) (global.get $used)))
