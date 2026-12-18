// @export sqrt64(f64)
// @export sqrt32(f32)
// @export hypot2(f64,f64)
// @export newton_sqrt(fr:0:1000000)
// @export rsqrt_est(f32)
double sqrt64(double x) { return __builtin_sqrt(x); }
float sqrt32(float x) { return __builtin_sqrtf(x); }
double hypot2(double a, double b) { return __builtin_sqrt(a * a + b * b); }
double newton_sqrt(double x) {
  if (x <= 0.0) return 0.0;
  double g = x > 1.0 ? x * 0.5 : 1.0;
  for (int i = 0; i < 40; i++) { double n = 0.5 * (g + x / g); if (n == g) break; g = n; }
  return g;
}
float rsqrt_est(float x) {
  union { float f; unsigned u; } v; v.f = x;
  v.u = 0x5f3759dfu - (v.u >> 1);
  return v.f * (1.5f - 0.5f * x * v.f * v.f);
}
