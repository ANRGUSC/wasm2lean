// @export bswap32v(ptr:64,u4)
// @export rev16(ptr:16)
// @export rev64(i64)
#include <wasm_simd128.h>
void bswap32v(unsigned *p, int blocks) { for (int i = 0; i < blocks; i++) { v128_t v = wasm_v128_load(p + 4 * i); wasm_v128_store(p + 4 * i, wasm_i8x16_shuffle(v, v, 3, 2, 1, 0, 7, 6, 5, 4, 11, 10, 9, 8, 15, 14, 13, 12)); } }
void rev16(unsigned char *p) { v128_t v = wasm_v128_load(p); wasm_v128_store(p, wasm_i8x16_swizzle(v, wasm_i8x16_const(15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0))); }
unsigned long long rev64(unsigned long long x) { v128_t v = wasm_i64x2_splat(x); return wasm_i64x2_extract_lane(wasm_i8x16_shuffle(v, v, 7, 6, 5, 4, 3, 2, 1, 0, 7, 6, 5, 4, 3, 2, 1, 0), 0); }
