// @export xorshift32(i32)
// @export xorshift_n(i32,u100)
// @export lcg_n(i32,u100)
// @export xorshift64(i64)
unsigned xorshift32(unsigned x) { x ^= x << 13; x ^= x >> 17; x ^= x << 5; return x; }
unsigned xorshift_n(unsigned x, unsigned n) { while (n--) x = xorshift32(x); return x; }
unsigned lcg_n(unsigned x, unsigned n) { for (unsigned i = 0; i < n; i++) x = x * 1664525u + 1013904223u; return x; }
unsigned long long xorshift64(unsigned long long x) { x ^= x << 13; x ^= x >> 7; x ^= x << 17; return x; }
