__attribute__((import_module("limbs"), import_name("mul_small"))) unsigned mul_small(unsigned *a, unsigned n, unsigned k);
__attribute__((import_module("limbs"), import_name("add"))) unsigned add(unsigned *a, const unsigned *b, unsigned n);
__attribute__((import_module("limbs"), import_name("mod_small"))) unsigned mod_small(const unsigned *a, unsigned n, unsigned m);
static unsigned x[40], y[40];
/* n! modulo m, computed exactly on 40 limbs first */
__attribute__((export_name("factorial_mod"))) unsigned factorial_mod(unsigned n, unsigned m) {
  for (int i = 0; i < 40; i++) x[i] = 0;
  x[0] = 1;
  for (unsigned k = 2; k <= n; k++) if (mul_small(x, 40, k)) __builtin_trap();
  return mod_small(x, 40, m);
}
/* Fibonacci number n modulo m on 40 limbs */
__attribute__((export_name("fib_mod"))) unsigned fib_mod(unsigned n, unsigned m) {
  for (int i = 0; i < 40; i++) { x[i] = 0; y[i] = 0; }
  y[0] = 1;
  for (unsigned k = 0; k < n; k++) {
    if (k & 1) { if (add(y, x, 40)) __builtin_trap(); } else { if (add(x, y, 40)) __builtin_trap(); }
  }
  return mod_small(n & 1 ? x : y, 40, m);
}
