// @export reverse(ptr:160,ptr:160,u40)
// @export iota(ptr:160,u40,i32)
void reverse(const int *restrict a, int *restrict b, int n) { for (int i = 0; i < n; i++) b[i] = a[n - 1 - i]; }
void iota(int *a, int n, int s) { for (int i = 0; i < n; i++) a[i] = s + 3 * i; }
