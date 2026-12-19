(module
  (type $p (func (param i32) (result i32)))
  (table (export "tab") 2 funcref)
  (func $even (export "even") (param i32) (result i32)
    (if (result i32) (i32.eqz (local.get 0)) (then (i32.const 1))
      (else (call_indirect (type $p) (i32.sub (local.get 0) (i32.const 1)) (i32.const 1)))))
  (elem (i32.const 0) $even))
