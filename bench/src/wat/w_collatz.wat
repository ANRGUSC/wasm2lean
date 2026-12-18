;; @export steps(r:1:3000)
;; @export steps64(r:1:5000)
(module
  (func (export "steps") (param $n i32) (result i32) (local $s i32)
    (block $done (loop $l
      (br_if $done (i32.eq (local.get $n) (i32.const 1)))
      (local.set $n (if (result i32) (i32.and (local.get $n) (i32.const 1))
        (then (i32.add (i32.mul (local.get $n) (i32.const 3)) (i32.const 1)))
        (else (i32.shr_u (local.get $n) (i32.const 1)))))
      (local.set $s (i32.add (local.get $s) (i32.const 1)))
      (br $l)))
    (local.get $s))
  (func (export "steps64") (param $n i64) (result i32) (local $s i32)
    (block $done (loop $l
      (br_if $done (i64.eq (local.get $n) (i64.const 1)))
      (local.set $n (select (i64.add (i64.mul (local.get $n) (i64.const 3)) (i64.const 1)) (i64.shr_u (local.get $n) (i64.const 1)) (i32.wrap_i64 (i64.and (local.get $n) (i64.const 1)))))
      (local.set $s (i32.add (local.get $s) (i32.const 1)))
      (br $l)))
    (local.get $s)))
