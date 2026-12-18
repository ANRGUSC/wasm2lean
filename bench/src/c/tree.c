// @export heap_sum(small:124,u31)
// @export heap_depth(u31)
// @export is_min_heap(sorted:124,u31)
static int sum_at(const int *a, int n, int i) { if (i >= n) return 0; return a[i] + sum_at(a, n, 2 * i + 1) + sum_at(a, n, 2 * i + 2); }
int heap_sum(const int *a, int n) { return sum_at(a, n, 0); }
static int depth_at(int n, int i) { if (i >= n) return 0; int l = depth_at(n, 2 * i + 1), r = depth_at(n, 2 * i + 2); return 1 + (l > r ? l : r); }
int heap_depth(int n) { return depth_at(n, 0); }
int is_min_heap(const int *a, int n) { for (int i = 1; i < n; i++) if (a[(i - 1) / 2] > a[i]) return 0; return 1; }
