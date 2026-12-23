// @export dot(small:128,small:128,u32)
#include <wasm_simd128.h>
int dot(const int *a, const int *b, int n) { v128_t s = wasm_i32x4_splat(0); int i = 0; for (; i + 4 <= n; i += 4) s = wasm_i32x4_add(s, wasm_i32x4_mul(wasm_v128_load(a + i), wasm_v128_load(b + i))); int r = wasm_i32x4_extract_lane(s, 0) + wasm_i32x4_extract_lane(s, 1) + wasm_i32x4_extract_lane(s, 2) + wasm_i32x4_extract_lane(s, 3); for (; i < n; i++) r += a[i] * b[i]; return r; }
