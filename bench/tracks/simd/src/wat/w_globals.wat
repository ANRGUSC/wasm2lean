;; @export push(i32)
;; @export top()
(module
  (global $g (mut v128) (v128.const i32x4 9 8 7 6))
  (func (export "push") (param i32) (result i32)
    (global.set $g (i32x4.replace_lane 0 (i8x16.shuffle 0 1 2 3 0 1 2 3 4 5 6 7 8 9 10 11 (global.get $g) (global.get $g)) (local.get 0)))
    (i32x4.extract_lane 3 (global.get $g)))
  (func (export "top") (result i32) (i32x4.extract_lane 0 (global.get $g))))
