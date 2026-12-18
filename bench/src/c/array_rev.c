// @export reverse(ptr:96,u24)
// @export rotate_left(ptr:96,r:1:24,u30)
void reverse(int *a, int n) { for (int i = 0, j = n - 1; i < j; i++, j--) { int t = a[i]; a[i] = a[j]; a[j] = t; } }
void rotate_left(int *a, int n, int k) { k %= n; reverse(a, k); reverse(a + k, n - k); reverse(a, n); }
