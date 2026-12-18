(module
  (import "stack" "push" (func $push (param i32)))
  (memory 1)
  (data (i32.const 0) "\03\01\04\01\05\09\02\06")
  (func (export "produce") (param $n i32) (local $i i32)
    (block $d (loop $l
      (br_if $d (i32.ge_u (local.get $i) (local.get $n)))
      (call $push (i32.load8_u (i32.and (local.get $i) (i32.const 7))))
      (local.set $i (i32.add (local.get $i) (i32.const 1)))
      (br $l)))))
