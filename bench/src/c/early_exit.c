// @export find_first(small:64,u16,r:-100:100)
// @export all_positive(small:64,u16)
// @export any_zero(ptr:64,u64)
// @export find_pair(small:48,u12,ptr:4,ptr:4)
int find_first(const int *a, int n, int v) { for (int i = 0; i < n; i++) if (a[i] == v) return i; return -1; }
int all_positive(const int *a, int n) { for (int i = 0; i < n; i++) if (a[i] <= 0) return 0; return 1; }
int any_zero(const unsigned char *p, int n) { for (int i = 0; i < n; i++) if (!p[i]) return 1; return 0; }
int find_pair(const int *a, int n, int *pi, int *pj) { for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++) if (a[i] == a[j]) { *pi = i; *pj = j; return 1; } return 0; }
