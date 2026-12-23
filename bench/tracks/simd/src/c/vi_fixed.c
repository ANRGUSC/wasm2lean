// @export q15mul(ptr:16,ptr:16)
// @export dot16(ptr:16,ptr:16)
// @export avg(ptr:16,ptr:16)
// @export packs(ptr:16,ptr:16,ptr:16)
#include <wasm_simd128.h>
void q15mul(short *a, const short *b) { wasm_v128_store(a, wasm_i16x8_q15mulr_sat(wasm_v128_load(a), wasm_v128_load(b))); }
int dot16(const short *a, const short *b) { v128_t d = wasm_i32x4_dot_i16x8(wasm_v128_load(a), wasm_v128_load(b)); return wasm_i32x4_extract_lane(d, 0) + wasm_i32x4_extract_lane(d, 1) + wasm_i32x4_extract_lane(d, 2) + wasm_i32x4_extract_lane(d, 3); }
void avg(unsigned char *a, const unsigned char *b) { wasm_v128_store(a, wasm_u8x16_avgr(wasm_v128_load(a), wasm_v128_load(b))); }
void packs(const int *a, const int *b, short *o) { wasm_v128_store(o, wasm_i16x8_narrow_i32x4(wasm_v128_load(a), wasm_v128_load(b))); }
