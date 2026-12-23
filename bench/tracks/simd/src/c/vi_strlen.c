// @export vlen(str:60)
// @export vchr(str:60,r:32:126)
#include <wasm_simd128.h>
int vlen(const char *s) { const char *p = s; for (;;) { v128_t z = wasm_i8x16_eq(wasm_v128_load(p), wasm_i8x16_splat(0)); int m = wasm_i8x16_bitmask(z); if (m) return (int)(p - s) + __builtin_ctz(m); p += 16; } }
int vchr(const char *s, int c) { int i = 0; v128_t cc = wasm_i8x16_splat((char)c), zz = wasm_i8x16_splat(0); for (;; i += 16) { v128_t v = wasm_v128_load(s + i); unsigned a = wasm_i8x16_bitmask(wasm_i8x16_eq(v, cc)), z = wasm_i8x16_bitmask(wasm_i8x16_eq(v, zz)); if (a | z) { unsigned pa = a ? __builtin_ctz(a) : 99, pz = z ? __builtin_ctz(z) : 99; return pa < pz ? i + (int)pa : -1; } } }
