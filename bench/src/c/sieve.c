// @export sieve_count(u500)
// @export sieve_largest(u500)
static unsigned char comp[512];
static void run(unsigned n) {
  for (unsigned i = 0; i <= n; i++) comp[i] = 0;
  for (unsigned i = 2; i * i <= n; i++) if (!comp[i]) for (unsigned j = i * i; j <= n; j += i) comp[j] = 1;
}
unsigned sieve_count(unsigned n) { run(n); unsigned c = 0; for (unsigned i = 2; i <= n; i++) if (!comp[i]) c++; return c; }
unsigned sieve_largest(unsigned n) { run(n); for (unsigned i = n; i >= 2; i--) if (!comp[i]) return i; return 0; }
