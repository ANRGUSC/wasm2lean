;; @export guard(u4)
;; @export guard_loop(u12)
(module
  (func (export "guard") (param i32) (result i32)
    (if (i32.eq (local.get 0) (i32.const 3)) (then (unreachable)))
    (i32.mul (local.get 0) (i32.const 2)))
  (func (export "guard_loop") (param $n i32) (result i32) (local $i i32)
    (loop $l
      (if (i32.gt_u (local.get $i) (i32.const 8)) (then (unreachable)))
      (local.set $i (i32.add (local.get $i) (i32.const 1)))
      (br_if $l (i32.lt_u (local.get $i) (local.get $n))))
    (local.get $i)))
