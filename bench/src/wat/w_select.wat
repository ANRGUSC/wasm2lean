;; @export sel32(i32,i32,i32)
;; @export sel64(i64,i64,u1)
;; @export max3(i32,i32,i32)
(module
  (func (export "sel32") (param i32 i32 i32) (result i32) (select (local.get 0) (local.get 1) (local.get 2)))
  (func (export "sel64") (param i64 i64 i32) (result i64) (select (result i64) (local.get 0) (local.get 1) (local.get 2)))
  (func (export "max3") (param i32 i32 i32) (result i32) (local $m i32)
    (local.set $m (select (local.get 0) (local.get 1) (i32.gt_s (local.get 0) (local.get 1))))
    (select (local.get $m) (local.get 2) (i32.gt_s (local.get $m) (local.get 2)))))
