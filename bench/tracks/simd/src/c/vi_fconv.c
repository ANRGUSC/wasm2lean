// @export f2i(f32s:4,ptr:16)
// @export i2f(ptr:16,f32s:4)
// @export d2f(f64s:2)
// @export rnd(f32s:4)
#include <wasm_simd128.h>
void f2i(const float *a, int *o) { v128_t v = wasm_v128_load(a); wasm_v128_store(o, wasm_v128_xor(wasm_i32x4_trunc_sat_f32x4(v), wasm_u32x4_trunc_sat_f32x4(v))); }
void i2f(const int *a, float *o) { v128_t v = wasm_v128_load(a); wasm_v128_store(o, wasm_f32x4_sub(wasm_f32x4_convert_i32x4(v), wasm_f32x4_convert_u32x4(v))); }
float d2f(const double *a) { v128_t v = wasm_f32x4_demote_f64x2_zero(wasm_v128_load(a)); return wasm_f32x4_extract_lane(v, 0) * wasm_f32x4_extract_lane(v, 1) + wasm_f32x4_extract_lane(v, 2); }
void rnd(float *a) { v128_t v = wasm_v128_load(a); wasm_v128_store(a, wasm_f32x4_add(wasm_f32x4_nearest(v), wasm_f32x4_mul(wasm_f32x4_floor(v), wasm_f32x4_sqrt(wasm_f32x4_abs(wasm_f32x4_trunc(v)))))); }
