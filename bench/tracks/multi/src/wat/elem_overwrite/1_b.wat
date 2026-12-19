(module
  (import "a" "tab" (table 3 funcref))
  (func $new1 (result i32) (i32.const 21))
  (func $new2 (result i32) (i32.const 22))
  (elem (i32.const 1) $new1 $new2))
