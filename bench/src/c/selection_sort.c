// @export selection_sort(ptr:80,u20)
// @export min_index(ptr:80,r:1:20)
static void swap(int *x, int *y) { int t = *x; *x = *y; *y = t; }
int min_index(const int *a, int n) { int m = 0; for (int i = 1; i < n; i++) if (a[i] < a[m]) m = i; return m; }
void selection_sort(int *a, int n) { for (int i = 0; i + 1 < n; i++) { int m = i + min_index(a + i, n - i); if (m != i) swap(&a[i], &a[m]); } }
