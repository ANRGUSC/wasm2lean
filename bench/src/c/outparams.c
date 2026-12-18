// @export divmod(i32,r:1:1000,ptr:4,ptr:4)
// @export minmax_of(small:64,r:1:16,ptr:4,ptr:4)
// @export swap_if(ptr:4,ptr:4)
void divmod(unsigned a, unsigned b, unsigned *q, unsigned *r) { *q = a / b; *r = a % b; }
void minmax_of(const int *a, int n, int *mn, int *mx) { int lo = a[0], hi = a[0]; for (int i = 1; i < n; i++) { if (a[i] < lo) lo = a[i]; if (a[i] > hi) hi = a[i]; } *mn = lo; *mx = hi; }
int swap_if(int *a, int *b) { if (*a > *b) { int t = *a; *a = *b; *b = t; return 1; } return 0; }
