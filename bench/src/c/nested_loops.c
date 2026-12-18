// @export triangular(u60)
// @export count_pairs(small:64,u16,r:-50:50)
// @export pythag(u40)
unsigned triangular(unsigned n) { unsigned s = 0; for (unsigned i = 1; i <= n; i++) for (unsigned j = 1; j <= i; j++) s += 1; return s; }
int count_pairs(const int *a, int n, int target) { int c = 0; for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++) if (a[i] + a[j] == target) c++; return c; }
int pythag(int n) { int c = 0; for (int a = 1; a <= n; a++) for (int b = a; b <= n; b++) for (int k = b; k <= n; k++) if (a * a + b * b == k * k) c++; return c; }
