// @export dot_i8(ptr:80,ptr:80,u80)
// @export sum_i16(ptr:128,u64)
// @export scale16(ptr:96,u48,r:-300:300)
int dot_i8(const signed char *a, const signed char *b, int n) { int s = 0; for (int i = 0; i < n; i++) s += a[i] * b[i]; return s; }
long long sum_i16(const short *a, int n) { long long s = 0; for (int i = 0; i < n; i++) s += a[i]; return s; }
void scale16(short *a, int n, int k) { for (int i = 0; i < n; i++) a[i] = (short)((a[i] * k) >> 8); }
