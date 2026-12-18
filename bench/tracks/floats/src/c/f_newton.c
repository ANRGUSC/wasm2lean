// @export cbrt_newton(fr:-1000:1000)
// @export recip_newton(fr:1:100)
// @export inv_sqrt(fr:0:1000)
// @export agm(fr:1:100,fr:1:100)
double cbrt_newton(double x) {
  if (x == 0.0) return 0.0;
  double g = x > 0.0 ? 1.0 : -1.0;
  for (int i = 0; i < 60; i++) g = g - (g * g * g - x) / (3.0 * g * g);
  return g;
}
double recip_newton(double d) { double x = 0.01; for (int i = 0; i < 20; i++) x = x * (2.0 - d * x); return x; }
float inv_sqrt(float x) {
  union { float f; int i; } v; v.f = x;
  v.i = 0x5f3759df - (v.i >> 1);
  float y = v.f;
  y = y * (1.5f - 0.5f * x * y * y);
  return y * (1.5f - 0.5f * x * y * y);
}
double agm(double a, double b) { for (int i = 0; i < 12; i++) { double t = 0.5 * (a + b); b = __builtin_sqrt(a * b); a = t; } return a; }
