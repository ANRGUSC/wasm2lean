// @export isqrt(i32)
// @export icbrt(u100000)
// @export ilog2(i32)
unsigned isqrt(unsigned n) { unsigned lo = 0, hi = 65536; while (hi - lo > 1) { unsigned mid = (lo + hi) / 2; if (mid * mid <= n) lo = mid; else hi = mid; } return lo; }
unsigned icbrt(unsigned n) { unsigned r = 0; while ((r + 1) * (r + 1) * (r + 1) <= n) r++; return r; }
int ilog2(unsigned n) { int r = -1; while (n) { n >>= 1; r++; } return r; }
