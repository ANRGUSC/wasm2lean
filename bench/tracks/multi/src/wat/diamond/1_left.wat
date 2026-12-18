(module
  (import "counter" "bump" (func $bump (param i32) (result i32)))
  (func (export "go") (param i32) (result i32) (call $bump (i32.shl (local.get 0) (i32.const 1)))))
