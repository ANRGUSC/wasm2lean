(module
  (import "core" "ops" (table 8 funcref))
  (func $add (param i32 i32) (result i32) (i32.add (local.get 0) (local.get 1)))
  (func $sub (param i32 i32) (result i32) (i32.sub (local.get 0) (local.get 1)))
  (elem (i32.const 0) $add $sub))
