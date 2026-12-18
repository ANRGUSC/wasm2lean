// @export checked_index(small:32,u12)
// @export must_nonzero(u3)
// @export assert_sorted(sorted:32,u8)
int checked_index(const int *a, unsigned i) { if (i >= 8) __builtin_trap(); return a[i]; }
int must_nonzero(int x) { if (x == 0) __builtin_trap(); return 100 / x; }
int assert_sorted(const int *a, int n) { for (int i = 1; i < n; i++) if (a[i - 1] > a[i]) __builtin_trap(); return n; }
