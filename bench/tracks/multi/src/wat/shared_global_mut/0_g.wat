(module
  (global (export "acc") (mut i64) (i64.const 1))
  (func (export "double") (global.set 0 (i64.mul (global.get 0) (i64.const 2)))))
