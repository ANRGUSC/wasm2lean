// @export vmax(ptr:64,r:1:4)
// @export vminu8(ptr:64,r:1:4)
// @export clampv(ptr:16,i32,i32)
#include <wasm_simd128.h>
int vmax(const int *a, int blocks) { v128_t m = wasm_v128_load(a); for (int i = 1; i < blocks; i++) m = wasm_i32x4_max(m, wasm_v128_load(a + 4 * i)); m = wasm_i32x4_max(m, wasm_i32x4_shuffle(m, m, 2, 3, 0, 1)); m = wasm_i32x4_max(m, wasm_i32x4_shuffle(m, m, 1, 0, 3, 2)); return wasm_i32x4_extract_lane(m, 0); }
int vminu8(const unsigned char *a, int blocks) { v128_t m = wasm_v128_load(a); for (int i = 1; i < blocks; i++) m = wasm_u8x16_min(m, wasm_v128_load(a + 16 * i)); int r = 255; unsigned char t[16]; wasm_v128_store(t, m); for (int i = 0; i < 16; i++) if (t[i] < r) r = t[i]; return r; }
void clampv(int *a, int lo, int hi) { wasm_v128_store(a, wasm_i32x4_min(wasm_i32x4_max(wasm_v128_load(a), wasm_i32x4_splat(lo)), wasm_i32x4_splat(hi))); }
