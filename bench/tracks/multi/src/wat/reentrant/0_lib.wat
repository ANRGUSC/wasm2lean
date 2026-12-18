(module
  (type $cb (func (param i32)))
  (table (export "tab") 4 funcref)
  ;; call the callback in slot 0 for i = n-1 .. 0
  (func (export "each") (param $n i32)
    (block $d (loop $l
      (br_if $d (i32.eqz (local.get $n)))
      (local.set $n (i32.sub (local.get $n) (i32.const 1)))
      (call_indirect (type $cb) (local.get $n) (i32.const 0))
      (br $l)))))
