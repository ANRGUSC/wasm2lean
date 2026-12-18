// @export powr(fr:-2:2,u8)
// @export fact_d(u30)
// @export fib_d(u60)
// @export binom(u30,u30)
double powr(double x, unsigned n) { if (n == 0) return 1.0; double h = powr(x, n / 2); return n & 1 ? h * h * x : h * h; }
double fact_d(unsigned n) { return n < 2 ? 1.0 : (double)n * fact_d(n - 1); }
double fib_d(unsigned n) { double a = 0.0, b = 1.0; while (n--) { double t = a + b; a = b; b = t; } return a; }
double binom(unsigned n, unsigned k) { if (k > n) return 0.0; double r = 1.0; for (unsigned i = 1; i <= k; i++) r = r * (double)(n - k + i) / (double)i; return r; }
