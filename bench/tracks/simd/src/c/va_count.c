// @export count_eq(ptr:150,u150,u255)
// @export count_gt(small:160,u40,r:-50:50)
int count_eq(const unsigned char *a, int n, int c) { int k = 0; for (int i = 0; i < n; i++) k += a[i] == c; return k; }
int count_gt(const int *a, int n, int t) { int k = 0; for (int i = 0; i < n; i++) k += a[i] > t; return k; }
