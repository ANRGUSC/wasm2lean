// @export sum(ptr:256,u64)
// @export sumsq(small:256,u64)
// @export sum_u8(ptr:200,u200)
int sum(const int *a, int n) { int s = 0; for (int i = 0; i < n; i++) s += a[i]; return s; }
int sumsq(const int *a, int n) { int s = 0; for (int i = 0; i < n; i++) s += a[i] * a[i]; return s; }
unsigned sum_u8(const unsigned char *a, int n) { unsigned s = 0; for (int i = 0; i < n; i++) s += a[i]; return s; }
