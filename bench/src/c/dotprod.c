// @export dot(small:64,small:64,u16)
// @export saxpy(i32,small:64,ptr:64,u16)
// @export dot64(ptr:64,ptr:64,u8)
int dot(const int *a, const int *b, int n) { int s = 0; for (int i = 0; i < n; i++) s += a[i] * b[i]; return s; }
void saxpy(int k, const int *x, int *y, int n) { for (int i = 0; i < n; i++) y[i] += k * x[i]; }
long long dot64(const long long *a, const long long *b, int n) { long long s = 0; for (int i = 0; i < n; i++) s += a[i] * b[i]; return s; }
