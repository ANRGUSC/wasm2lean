(module
  (import "a" "x" (global $x (mut i32)))
  (export "x" (global $x))
  (func (export "twice") (global.set $x (i32.mul (global.get $x) (i32.const 2)))))
