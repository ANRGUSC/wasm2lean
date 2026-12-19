(module
  (import "owner" "mem" (memory 1 4))
  (import "owner" "pages" (func $pages (result i32)))
  (import "owner" "peek" (func $peek (param i32) (result i32)))
  ;; grow by n pages here, write into the last page, read it through the owner
  (func (export "run") (param $n i32) (result i32) (local $old i32) (local $a i32)
    (local.set $old (memory.grow (local.get $n)))
    (if (i32.eq (local.get $old) (i32.const -1)) (then (return (i32.sub (i32.const 0) (call $pages)))))
    (local.set $a (i32.sub (i32.mul (memory.size) (i32.const 65536)) (i32.const 4)))
    (i32.store (local.get $a) (i32.const 0x5eed))
    (i32.add (i32.add (call $peek (local.get $a)) (i32.shl (call $pages) (i32.const 16))) (i32.shl (local.get $old) (i32.const 24))))
  (func (export "too_far") (result i32) (call $peek (i32.const 65536))))
