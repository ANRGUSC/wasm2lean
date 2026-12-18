(module
  (global $balance (mut i32) (i32.const 100))
  (func (export "withdraw") (param i32) (result i32)
    (if (i32.gt_u (local.get 0) (global.get $balance)) (then (unreachable)))
    (global.set $balance (i32.sub (global.get $balance) (local.get 0)))
    (global.get $balance)))
