// @export prefix_sums(ptr:96,u24)
// @export kadane(small:96,r:1:24)
// @export running_max(ptr:96,u24)
void prefix_sums(int *a, int n) { for (int i = 1; i < n; i++) a[i] += a[i - 1]; }
int kadane(const int *a, int n) { int best = a[0], cur = a[0]; for (int i = 1; i < n; i++) { cur = cur > 0 ? cur + a[i] : a[i]; if (cur > best) best = cur; } return best; }
void running_max(int *a, int n) { for (int i = 1; i < n; i++) if (a[i] < a[i - 1]) a[i] = a[i - 1]; }
