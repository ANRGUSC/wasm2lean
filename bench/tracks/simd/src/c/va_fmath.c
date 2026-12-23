// @export poly(f64s:16,u16)
// @export absdiff(f32s:20,f32s:20,f32s:20,u20)
// @export recip(f32s:16,u16)
void poly(double *a, int n) { for (int i = 0; i < n; i++) { double x = a[i]; a[i] = (x * 0.5 + 1.25) * x - 3.0; } }
void absdiff(const float *restrict a, const float *restrict b, float *restrict c, int n) { for (int i = 0; i < n; i++) c[i] = __builtin_fabsf(a[i] - b[i]); }
void recip(float *a, int n) { for (int i = 0; i < n; i++) a[i] = 1.0f / (a[i] * a[i] + 1.0f); }
