// @export sum_naive(f64s:16,u16)
// @export sum_kahan(f64s:16,u16)
// @export mean32(f32s:16,u16)
// @export variance(f64s:8,u8)
double sum_naive(const double *a, int n) { double s = 0.0; for (int i = 0; i < n; i++) s += a[i]; return s; }
double sum_kahan(const double *a, int n) {
  double s = 0.0, c = 0.0;
  for (int i = 0; i < n; i++) { double y = a[i] - c; double t = s + y; c = (t - s) - y; s = t; }
  return s;
}
float mean32(const float *a, int n) { if (n == 0) return 0.0f; float s = 0.0f; for (int i = 0; i < n; i++) s += a[i]; return s / (float)n; }
double variance(const double *a, int n) {
  if (n < 2) return 0.0;
  double m = 0.0; for (int i = 0; i < n; i++) m += a[i]; m /= n;
  double v = 0.0; for (int i = 0; i < n; i++) { double d = a[i] - m; v += d * d; }
  return v / (n - 1);
}
