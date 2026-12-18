(module
  (func (export "divmod") (param i64 i64) (result i64 i64)
    (i64.div_u (local.get 0) (local.get 1)) (i64.rem_u (local.get 0) (local.get 1)))
  (func (export "mix") (param i32 i64 f64) (result f64)
    (f64.add (f64.convert_i64_s (i64.add (i64.extend_i32_s (local.get 0)) (local.get 1))) (local.get 2)))
  (func (export "bits") (param f32) (result i32) (i32.reinterpret_f32 (f32.neg (local.get 0)))))
