(module
  (import "store" "mem" (memory 1))
  (import "store" "sum" (func $sum (param i32 i32) (result i32)))
  ;; write n bytes i*k at 256, let the owner of the memory add them up
  (func (export "run") (param $n i32) (param $k i32) (result i32) (local $i i32)
    (block $d (loop $l
      (br_if $d (i32.ge_u (local.get $i) (local.get $n)))
      (i32.store8 (i32.add (i32.const 256) (local.get $i)) (i32.mul (local.get $i) (local.get $k)))
      (local.set $i (i32.add (local.get $i) (i32.const 1)))
      (br $l)))
    (call $sum (i32.const 256) (local.get $n)))
  (func (export "edge") (result i32)
    (i32.store (i32.const 65532) (i32.const 0x01020304))
    (call $sum (i32.const 65532) (i32.const 4)))
  (func (export "past_end") (result i32) (call $sum (i32.const 65534) (i32.const 4))))
