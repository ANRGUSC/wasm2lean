(module
  (import "lib" "tab" (table 4 funcref))
  (import "lib" "each" (func $each (param i32)))
  (memory 1)
  (global $sum (mut i32) (i32.const 0))
  (func $visit (param i32)
    ;; changes the caller's own memory and global while the caller waits in `each`
    (i32.store (i32.shl (local.get 0) (i32.const 2)) (i32.mul (local.get 0) (local.get 0)))
    (global.set $sum (i32.add (global.get $sum) (local.get 0))))
  (elem (i32.const 0) $visit)
  (func (export "run") (param $n i32) (result i32) (local $before i32)
    (i32.store (i32.const 12) (i32.const 0xdead))
    (local.set $before (i32.load (i32.const 12)))
    (call $each (local.get $n))
    ;; what the callback wrote is visible after the call returns
    (i32.add (i32.add (i32.load (i32.const 12)) (global.get $sum)) (i32.shl (local.get $before) (i32.const 16)))))
