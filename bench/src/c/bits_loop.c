// @export popcount_loop(i32)
// @export parity(i32)
// @export reverse_bits(i32)
// @export is_pow2(i32)
int popcount_loop(unsigned x) { int c = 0; while (x) { x &= x - 1; c++; } return c; }
int parity(unsigned x) { x ^= x >> 16; x ^= x >> 8; x ^= x >> 4; x ^= x >> 2; x ^= x >> 1; return x & 1; }
unsigned reverse_bits(unsigned x) {
  unsigned r = 0;
  for (int i = 0; i < 32; i++) { r = (r << 1) | (x & 1); x >>= 1; }
  return r;
}
int is_pow2(unsigned x) { return x != 0 && (x & (x - 1)) == 0; }
