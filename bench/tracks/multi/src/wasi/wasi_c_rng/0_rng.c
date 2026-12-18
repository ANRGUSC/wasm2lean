// @build own
static unsigned long long s[2] = { 0x9e3779b97f4a7c15ull, 0xbf58476d1ce4e5b9ull };
__attribute__((export_name("seed"))) void seed(unsigned x) { s[0] ^= x; s[1] += (unsigned long long)x << 32; }
/* xorshift128+ */
__attribute__((export_name("next"))) unsigned long long next(void) {
  unsigned long long x = s[0], y = s[1];
  s[0] = y; x ^= x << 23; s[1] = x ^ y ^ (x >> 17) ^ (y >> 26);
  return s[1] + y;
}
