// @export mul_wide(i32,i32,i32,i32)
// @export abs2(i64,i64)
// @export cmp2(i64,i64)
// @export shifts2(i64,i64,i32)
#include <wasm_simd128.h>
unsigned long long mul_wide(unsigned a, unsigned b, unsigned c, unsigned d) { v128_t r = wasm_u64x2_extmul_low_u32x4(wasm_i32x4_make(a, b, 0, 0), wasm_i32x4_make(c, d, 0, 0)); return wasm_i64x2_extract_lane(r, 0) ^ wasm_i64x2_extract_lane(r, 1); }
long long abs2(long long a, long long b) { v128_t r = wasm_i64x2_abs(wasm_i64x2_make(a, b)); return wasm_i64x2_extract_lane(r, 0) + wasm_i64x2_extract_lane(r, 1); }
int cmp2(long long a, long long b) { v128_t x = wasm_i64x2_make(a, b), y = wasm_i64x2_make(b, a); return wasm_i64x2_bitmask(wasm_i64x2_lt(x, y)) * 4 + wasm_i64x2_bitmask(wasm_i64x2_eq(x, y)); }
unsigned long long shifts2(unsigned long long a, unsigned long long b, unsigned n) { v128_t x = wasm_i64x2_make(a, b); v128_t r = wasm_v128_xor(wasm_v128_xor(wasm_i64x2_shl(x, n), wasm_u64x2_shr(x, n)), wasm_i64x2_shr(x, n)); return wasm_i64x2_extract_lane(r, 0) ^ wasm_i64x2_extract_lane(r, 1); }
