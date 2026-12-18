(module
  ;; owns the memory; formats numbers into it
  (memory (export "memory") 1)
  (data (i32.const 0) "0123456789abcdef")
  ;; write x as 8 hex digits and a newline at p; returns the length
  (func (export "hex") (param $p i32) (param $x i32) (result i32) (local $i i32)
    (block $d (loop $l
      (br_if $d (i32.eq (local.get $i) (i32.const 8)))
      (i32.store8 (i32.add (local.get $p) (local.get $i))
        (i32.load8_u (i32.and (i32.shr_u (local.get $x) (i32.sub (i32.const 28) (i32.shl (local.get $i) (i32.const 2)))) (i32.const 15))))
      (local.set $i (i32.add (local.get $i) (i32.const 1)))
      (br $l)))
    (i32.store8 (i32.add (local.get $p) (i32.const 8)) (i32.const 10))
    (i32.const 9)))
