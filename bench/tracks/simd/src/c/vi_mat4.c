// @export matvec(f32s:16,f32s:4,f32s:4)
// @export transpose4(f32s:16)
// @export hsum(f32s:4)
#include <wasm_simd128.h>
void matvec(const float *m, const float *v, float *o) { v128_t r = wasm_f32x4_mul(wasm_v128_load(m), wasm_v128_load32_splat(v)); for (int i = 1; i < 4; i++) r = wasm_f32x4_add(r, wasm_f32x4_mul(wasm_v128_load(m + 4 * i), wasm_v128_load32_splat(v + i))); wasm_v128_store(o, r); }
void transpose4(float *m) { v128_t a = wasm_v128_load(m), b = wasm_v128_load(m + 4), c = wasm_v128_load(m + 8), d = wasm_v128_load(m + 12); v128_t e = wasm_i32x4_shuffle(a, b, 0, 4, 1, 5), f = wasm_i32x4_shuffle(a, b, 2, 6, 3, 7), g = wasm_i32x4_shuffle(c, d, 0, 4, 1, 5), h = wasm_i32x4_shuffle(c, d, 2, 6, 3, 7); wasm_v128_store(m, wasm_i64x2_shuffle(e, g, 0, 2)); wasm_v128_store(m + 4, wasm_i64x2_shuffle(e, g, 1, 3)); wasm_v128_store(m + 8, wasm_i64x2_shuffle(f, h, 0, 2)); wasm_v128_store(m + 12, wasm_i64x2_shuffle(f, h, 1, 3)); }
float hsum(const float *v) { v128_t a = wasm_v128_load(v); v128_t b = wasm_f32x4_add(a, wasm_i32x4_shuffle(a, a, 2, 3, 0, 1)); return wasm_f32x4_extract_lane(b, 0) + wasm_f32x4_extract_lane(b, 1); }
