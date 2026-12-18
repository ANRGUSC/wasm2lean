// @export bsearch_idx(sorted:128,u32,r:-30:120)
// @export lower_bound(sorted:128,u32,r:-30:120)
int bsearch_idx(const int *a, int n, int key) { int lo = 0, hi = n - 1; while (lo <= hi) { int mid = lo + (hi - lo) / 2; if (a[mid] == key) return mid; if (a[mid] < key) lo = mid + 1; else hi = mid - 1; } return -1; }
int lower_bound(const int *a, int n, int key) { int lo = 0, hi = n; while (lo < hi) { int mid = (lo + hi) / 2; if (a[mid] < key) lo = mid + 1; else hi = mid; } return lo; }
