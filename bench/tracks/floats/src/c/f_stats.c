// @export range_arr(f32s:16,r:1:16)
// @export argmax(f64s:8,r:1:8)
// @export count_above(f32s:16,u16,fr:-50:50)
// @export any_nan(ptr:64,u8)
float range_arr(const float *a, int n) { float lo = a[0], hi = a[0]; for (int i = 1; i < n; i++) { if (a[i] < lo) lo = a[i]; if (a[i] > hi) hi = a[i]; } return hi - lo; }
int argmax(const double *a, int n) { int k = 0; for (int i = 1; i < n; i++) if (a[i] > a[k]) k = i; return k; }
int count_above(const float *a, int n, float t) { int c = 0; for (int i = 0; i < n; i++) c += a[i] > t; return c; }
int any_nan(const double *a, int n) { for (int i = 0; i < n; i++) if (a[i] != a[i]) return i + 1; return 0; }
