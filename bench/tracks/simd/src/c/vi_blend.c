// @export blend(ptr:16,ptr:16,u255)
// @export brighten(ptr:16,u255)
// @export grey(ptr:16)
#include <wasm_simd128.h>
void blend(unsigned char *a, const unsigned char *b, int t) { v128_t va = wasm_v128_load(a), vb = wasm_v128_load(b), wt = wasm_i16x8_splat((short)t), wi = wasm_i16x8_splat((short)(255 - t)); v128_t lo = wasm_i16x8_add(wasm_i16x8_mul(wasm_u16x8_extend_low_u8x16(va), wi), wasm_i16x8_mul(wasm_u16x8_extend_low_u8x16(vb), wt)); v128_t hi = wasm_i16x8_add(wasm_i16x8_mul(wasm_u16x8_extend_high_u8x16(va), wi), wasm_i16x8_mul(wasm_u16x8_extend_high_u8x16(vb), wt)); wasm_v128_store(a, wasm_u8x16_narrow_i16x8(wasm_u16x8_shr(lo, 8), wasm_u16x8_shr(hi, 8))); }
void brighten(unsigned char *a, int k) { wasm_v128_store(a, wasm_u8x16_add_sat(wasm_v128_load(a), wasm_i8x16_splat((char)k))); }
int grey(const unsigned char *a) { v128_t v = wasm_v128_load(a); v128_t s = wasm_u32x4_extadd_pairwise_u16x8(wasm_u16x8_extadd_pairwise_u8x16(v)); return wasm_i32x4_extract_lane(s, 0) + 2 * wasm_i32x4_extract_lane(s, 1) + 3 * wasm_i32x4_extract_lane(s, 2) + 4 * wasm_i32x4_extract_lane(s, 3); }
