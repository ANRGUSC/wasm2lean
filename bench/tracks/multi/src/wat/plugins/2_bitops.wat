(module
  (import "core" "ops" (table 8 funcref))
  (import "core" "dispatch" (func $dispatch (param i32 i32 i32) (result i32)))
  (func $and (param i32 i32) (result i32) (i32.and (local.get 0) (local.get 1)))
  (func $rotl (param i32 i32) (result i32) (i32.rotl (local.get 0) (local.get 1)))
  ;; an operation that itself dispatches: a - (a & b)
  (func $clear (param i32 i32) (result i32)
    (call $dispatch (i32.const 1) (local.get 0) (call $dispatch (i32.const 4) (local.get 0) (local.get 1))))
  (elem (i32.const 4) $and $rotl $clear))
