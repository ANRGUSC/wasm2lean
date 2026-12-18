// @export is_prime(u5000)
// @export count_primes(u400)
// @export next_prime(u3000)
int is_prime(unsigned n) { if (n < 2) return 0; for (unsigned d = 2; d * d <= n; d++) if (n % d == 0) return 0; return 1; }
unsigned count_primes(unsigned n) { unsigned c = 0; for (unsigned i = 0; i < n; i++) c += is_prime(i); return c; }
unsigned next_prime(unsigned n) { do { n++; } while (!is_prime(n)); return n; }
