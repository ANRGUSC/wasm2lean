;; @export pick(u8)
;; @export pick_loop(u6,u20)
(module
  (func (export "pick") (param i32) (result i32)
    (block $d (block $c4 (block $c3 (block $c2 (block $c1 (block $c0
      (br_table $c0 $c1 $c2 $c3 $c4 $c2 $d (local.get 0)))
      (return (i32.const 100)))
      (return (i32.const 201)))
      (return (i32.const 302)))
      (return (i32.const 403)))
      (return (i32.const 504)))
    (i32.const -1))
  (func (export "pick_loop") (param $s i32) (param $n i32) (result i32) (local $acc i32)
    (block $out
      (loop $top
        (br_if $out (i32.eqz (local.get $n)))
        (block $b2 (block $b1 (block $b0
          (br_table $b0 $b1 $b2 $b0 (i32.rem_u (local.get $s) (i32.const 5))))
          (local.set $acc (i32.add (local.get $acc) (i32.const 1))) (br $b2))
          (local.set $acc (i32.mul (local.get $acc) (i32.const 3))))
        (local.set $s (i32.add (local.get $s) (i32.const 7)))
        (local.set $n (i32.sub (local.get $n) (i32.const 1)))
        (br $top)))
    (local.get $acc)))
