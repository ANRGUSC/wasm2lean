;; @export find(u40)
;; @export ret_nested(i32)
(module
  (func (export "find") (param $limit i32) (result i32) (local $i i32)
    (loop $l
      (if (i32.eq (i32.rem_u (i32.mul (local.get $i) (local.get $i)) (i32.const 17)) (i32.const 13))
        (then (return (local.get $i))))
      (local.set $i (i32.add (local.get $i) (i32.const 1)))
      (br_if $l (i32.lt_u (local.get $i) (local.get $limit))))
    (i32.const -1))
  (func (export "ret_nested") (param i32) (result i32)
    (block (block (block
      (if (i32.lt_s (local.get 0) (i32.const 0)) (then (return (i32.const -1))))
      (br_if 1 (i32.gt_s (local.get 0) (i32.const 100))))
      (return (i32.const 50)))
      (return (i32.const 150)))
    (i32.const 0)))
