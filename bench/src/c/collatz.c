// @export collatz_steps(r:1:3000)
// @export collatz_max(r:1:2000)
unsigned collatz_steps(unsigned n) { unsigned s = 0; while (n != 1) { n = (n & 1) ? 3 * n + 1 : n / 2; s++; } return s; }
unsigned collatz_max(unsigned n) { unsigned m = n; while (n != 1) { n = (n & 1) ? 3 * n + 1 : n / 2; if (n > m) m = n; } return m; }
