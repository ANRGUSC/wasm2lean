/* little-endian arrays of 32-bit limbs */
__attribute__((export_name("mul_small"))) unsigned mul_small(unsigned *a, unsigned n, unsigned k) {
  unsigned long long carry = 0;
  for (unsigned i = 0; i < n; i++) { unsigned long long t = (unsigned long long)a[i] * k + carry; a[i] = (unsigned)t; carry = t >> 32; }
  return (unsigned)carry;
}
__attribute__((export_name("add"))) unsigned add(unsigned *a, const unsigned *b, unsigned n) {
  unsigned carry = 0;
  for (unsigned i = 0; i < n; i++) { unsigned long long t = (unsigned long long)a[i] + b[i] + carry; a[i] = (unsigned)t; carry = (unsigned)(t >> 32); }
  return carry;
}
__attribute__((export_name("mod_small"))) unsigned mod_small(const unsigned *a, unsigned n, unsigned m) {
  unsigned long long r = 0;
  for (unsigned i = n; i-- > 0;) r = ((r << 32) | a[i]) % m;
  return (unsigned)r;
}
