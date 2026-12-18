;; @export deep(u6)
;; @export unwind(i32,u3)
(module
  (func (export "deep") (param $x i32) (result i32) (local $r i32)
    (block $a
      (block $b
        (block $c
          (block $d
            (br_if $d (i32.eq (local.get $x) (i32.const 0)))
            (br_if $c (i32.eq (local.get $x) (i32.const 1)))
            (br_if $b (i32.eq (local.get $x) (i32.const 2)))
            (br_if $a (i32.eq (local.get $x) (i32.const 3)))
            (local.set $r (i32.const 1000)))
          (local.set $r (i32.add (local.get $r) (i32.const 1))))
        (local.set $r (i32.add (local.get $r) (i32.const 10))))
      (local.set $r (i32.add (local.get $r) (i32.const 100))))
    (local.get $r))
  (func (export "unwind") (param $x i32) (param $k i32) (result i32)
    (block $out (result i32)
      (i32.const 11) (i32.const 22)
      (block $in (result i32)
        (i32.const 33)
        (local.get $x)
        (br_if $out (i32.eq (local.get $k) (i32.const 1)))
        (br_if $in (i32.eq (local.get $k) (i32.const 2)))
        (drop) (drop)
        (i32.const 44))
      (i32.add) (i32.add))))
