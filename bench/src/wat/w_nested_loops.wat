;; @export mul_table(u12,u12)
;; @export break_outer(u15)
(module
  (func (export "mul_table") (param $a i32) (param $b i32) (result i32) (local $i i32) (local $j i32) (local $s i32)
    (block $oi (loop $li
      (br_if $oi (i32.ge_u (local.get $i) (local.get $a)))
      (local.set $j (i32.const 0))
      (block $oj (loop $lj
        (br_if $oj (i32.ge_u (local.get $j) (local.get $b)))
        (local.set $s (i32.add (local.get $s) (i32.mul (local.get $i) (local.get $j))))
        (local.set $j (i32.add (local.get $j) (i32.const 1)))
        (br $lj)))
      (local.set $i (i32.add (local.get $i) (i32.const 1)))
      (br $li)))
    (local.get $s))
  (func (export "break_outer") (param $n i32) (result i32) (local $i i32) (local $j i32)
    (block $out
      (loop $li
        (local.set $j (i32.const 0))
        (loop $lj
          (br_if $out (i32.eq (i32.mul (local.get $i) (local.get $j)) (i32.const 42)))
          (local.set $j (i32.add (local.get $j) (i32.const 1)))
          (br_if $lj (i32.lt_u (local.get $j) (local.get $n))))
        (local.set $i (i32.add (local.get $i) (i32.const 1)))
        (br_if $li (i32.lt_u (local.get $i) (local.get $n)))))
    (i32.add (i32.mul (local.get $i) (i32.const 100)) (local.get $j))))
