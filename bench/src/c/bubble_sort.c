// @export bubble_sort(ptr:80,u20)
// @export is_sorted(sorted:80,u20)
// @export is_sorted_rand(ptr:80,u6)
void bubble_sort(int *a, int n) { for (int i = 0; i < n; i++) for (int j = 0; j + 1 < n - i; j++) if (a[j] > a[j + 1]) { int t = a[j]; a[j] = a[j + 1]; a[j + 1] = t; } }
int is_sorted(const int *a, int n) { for (int i = 1; i < n; i++) if (a[i - 1] > a[i]) return 0; return 1; }
int is_sorted_rand(const int *a, int n) { return is_sorted(a, n); }
