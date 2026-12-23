// @export gather(ptr:32,u7,u7)
// @export scatter(ptr:32,i32,i32)
// @export widen_load(ptr:8)
// @export mask_store(ptr:16,ptr:16,i32)
#include <wasm_simd128.h>
int gather(const int *p, unsigned i, unsigned j) { v128_t v = wasm_v128_load32_zero(p + (i & 7)); v = wasm_v128_load32_lane(p + (j & 7), v, 2); return wasm_i32x4_extract_lane(v, 0) * 3 + wasm_i32x4_extract_lane(v, 1) + wasm_i32x4_extract_lane(v, 2); }
void scatter(int *p, int x, int y) { v128_t v = wasm_i32x4_make(x, y, x ^ y, x + y); wasm_v128_store32_lane(p + 1, v, 3); wasm_v128_store16_lane(p + 3, v, 5); wasm_v128_store8_lane(p + 5, v, 0); wasm_v128_store64_lane(p + 6, v, 1); }
int widen_load(const signed char *p) { v128_t v = wasm_i16x8_load8x8(p); return wasm_i16x8_extract_lane(v, 0) * wasm_i16x8_extract_lane(v, 7) + wasm_i16x8_extract_lane(v, 3); }
void mask_store(unsigned char *d, const unsigned char *s, int m) { v128_t k = wasm_i32x4_splat(m); wasm_v128_store(d, wasm_v128_bitselect(wasm_v128_load(s), wasm_v128_load(d), k)); }
