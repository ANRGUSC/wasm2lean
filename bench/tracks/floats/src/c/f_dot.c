// @export dot32(f32s:8,f32s:8,u8)
// @export dot64(f64s:8,f64s:8,u8)
// @export norm2(f64s:8,u8)
// @export axpy(f64s:8,f64s:8,fr:-3:3,u8)
float dot32(const float *a, const float *b, int n) { float s = 0.0f; for (int i = 0; i < n; i++) s += a[i] * b[i]; return s; }
double dot64(const double *a, const double *b, int n) { double s = 0.0; for (int i = 0; i < n; i++) s += a[i] * b[i]; return s; }
double norm2(const double *a, int n) { double s = 0.0; for (int i = 0; i < n; i++) s += a[i] * a[i]; return __builtin_sqrt(s); }
void axpy(double *y, const double *x, double a, int n) { for (int i = 0; i < n; i++) y[i] += a * x[i]; }
