// @export fact_iter(u25)
// @export fact_rec(u25)
// @export binom(u20,u20)
typedef unsigned long long u64;
u64 fact_iter(unsigned n) { u64 r = 1; for (unsigned i = 2; i <= n; i++) r *= i; return r; }
u64 fact_rec(unsigned n) { return n <= 1 ? 1 : n * fact_rec(n - 1); }
u64 binom(unsigned n, unsigned k) { if (k > n) return 0; u64 r = 1; for (unsigned i = 1; i <= k; i++) { r = r * (n - k + i) / i; } return r; }
