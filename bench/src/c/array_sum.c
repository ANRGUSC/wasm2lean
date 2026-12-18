// @export sum(ptr:128,u32)
// @export sum_sq(small:128,u32)
// @export max_elem(ptr:128,r:1:32)
// @export count_neg(ptr:128,u32)
int sum(const int *a, int n) { int s = 0; for (int i = 0; i < n; i++) s += a[i]; return s; }
int sum_sq(const int *a, int n) { int s = 0; for (int i = 0; i < n; i++) s += a[i] * a[i]; return s; }
int max_elem(const int *a, int n) { int m = a[0]; for (int i = 1; i < n; i++) if (a[i] > m) m = a[i]; return m; }
int count_neg(const int *a, int n) { int c = 0; for (int i = 0; i < n; i++) c += a[i] < 0; return c; }
