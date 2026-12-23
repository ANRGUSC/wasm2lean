// @export quarter(ptr:64)
// @export rounds(ptr:64,u6)
#include <wasm_simd128.h>
#define ROT(v, n) wasm_v128_or(wasm_i32x4_shl(v, n), wasm_u32x4_shr(v, 32 - (n)))
static inline void qr(v128_t *a, v128_t *b, v128_t *c, v128_t *d) { *a = wasm_i32x4_add(*a, *b); *d = ROT(wasm_v128_xor(*d, *a), 16); *c = wasm_i32x4_add(*c, *d); *b = ROT(wasm_v128_xor(*b, *c), 12); *a = wasm_i32x4_add(*a, *b); *d = ROT(wasm_v128_xor(*d, *a), 8); *c = wasm_i32x4_add(*c, *d); *b = ROT(wasm_v128_xor(*b, *c), 7); }
void quarter(unsigned *s) { v128_t a = wasm_v128_load(s), b = wasm_v128_load(s + 4), c = wasm_v128_load(s + 8), d = wasm_v128_load(s + 12); qr(&a, &b, &c, &d); wasm_v128_store(s, a); wasm_v128_store(s + 4, b); wasm_v128_store(s + 8, c); wasm_v128_store(s + 12, d); }
void rounds(unsigned *s, int n) { v128_t a = wasm_v128_load(s), b = wasm_v128_load(s + 4), c = wasm_v128_load(s + 8), d = wasm_v128_load(s + 12); for (int i = 0; i < n; i++) { qr(&a, &b, &c, &d); b = wasm_i32x4_shuffle(b, b, 1, 2, 3, 0); c = wasm_i32x4_shuffle(c, c, 2, 3, 0, 1); d = wasm_i32x4_shuffle(d, d, 3, 0, 1, 2); qr(&a, &b, &c, &d); b = wasm_i32x4_shuffle(b, b, 3, 0, 1, 2); c = wasm_i32x4_shuffle(c, c, 2, 3, 0, 1); d = wasm_i32x4_shuffle(d, d, 1, 2, 3, 0); } wasm_v128_store(s, a); wasm_v128_store(s + 4, b); wasm_v128_store(s + 8, c); wasm_v128_store(s + 12, d); }
