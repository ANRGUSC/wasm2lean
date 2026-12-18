// @export pop32(i32)
// @export lead0(i32)
// @export trail0(i32)
// @export bswap(i32)
// @export pop64(i64)
int pop32(unsigned x) { return __builtin_popcount(x); }
int lead0(unsigned x) { return x ? __builtin_clz(x) : 32; }
int trail0(unsigned x) { return x ? __builtin_ctz(x) : 32; }
unsigned bswap(unsigned x) { return __builtin_bswap32(x); }
int pop64(unsigned long long x) { return __builtin_popcountll(x); }
