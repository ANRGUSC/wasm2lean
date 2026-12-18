// @export sum64(ptr:64,u8)
// @export xor64(ptr:64,u8)
// @export max64(ptr:64,r:1:8)
typedef long long i64;
i64 sum64(const i64 *a, int n) { i64 s = 0; for (int i = 0; i < n; i++) s += a[i]; return s; }
unsigned long long xor64(const unsigned long long *a, int n) { unsigned long long s = 0; for (int i = 0; i < n; i++) s ^= a[i] >> (i & 7); return s; }
i64 max64(const i64 *a, int n) { i64 m = a[0]; for (int i = 1; i < n; i++) if (a[i] > m) m = a[i]; return m; }
