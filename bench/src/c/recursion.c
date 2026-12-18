// @export ackermann(u2,u3)
// @export hanoi(u12)
// @export pow_rec(i32,u30)
// @export sum_digits_rec(i32)
unsigned ackermann(unsigned m, unsigned n) { if (m == 0) return n + 1; if (n == 0) return ackermann(m - 1, 1); return ackermann(m - 1, ackermann(m, n - 1)); }
unsigned hanoi(unsigned n) { return n == 0 ? 0 : 2 * hanoi(n - 1) + 1; }
unsigned pow_rec(unsigned b, unsigned e) { if (e == 0) return 1; unsigned h = pow_rec(b, e / 2); return (e & 1) ? h * h * b : h * h; }
unsigned sum_digits_rec(unsigned n) { return n < 10 ? n : n % 10 + sum_digits_rec(n / 10); }
