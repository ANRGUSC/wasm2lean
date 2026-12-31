/* Loops whose lengths are inputs with thousands of values, for bench/test_loops.py: the first five can be proved for all lengths at once,
   the others are there to be refused.
   clang -Os -fno-builtin --target=wasm32 -c lengths.c -o lengths.o; wasm-ld --no-entry --gc-sections --strip-debug --export-dynamic
   --export=__heap_base lengths.o -o lengths.wasm */
typedef unsigned char u8;
typedef unsigned int u32;
#define FN(name) __attribute__((visibility("default"))) void cc2lean_##name

/* `out` is `a` followed by `b` */
FN(Join)(u32 na, u32 nb, const u8 *a, const u8 *b, u8 *out) {
    for (u32 i = 0; i < na; i++) out[i] = a[i];
    for (u32 i = 0; i < nb; i++) out[na + i] = b[i];
}
/* every byte grows by 7, in place */
FN(Lift)(u32 n, u8 *p) { for (u32 i = 0; i < n; i++) p[i] = (u8)(p[i] + 7); }
/* the bytes from `used` on become `v` */
FN(Pad)(u32 used, u32 n, u8 v, u8 *p) { while (used < n) p[used++] = v; }
/* through a static buffer, which keeps the old bytes: `p` gets the bytes of `q`, `q` those of `p` */
static u8 hold[4000];
FN(Trade)(u32 n, u8 *p, u8 *q) {
    for (u32 i = 0; i < n; i++) hold[i] = p[i];
    for (u32 i = 0; i < n; i++) p[i] = q[i];
    for (u32 i = 0; i < n; i++) q[i] = hold[i];
}
/* two places in one loop */
FN(Split)(u32 n, const u8 *s, u8 *lo, u8 *hi) {
    for (u32 i = 0; i < n; i++) { u8 x = s[i]; lo[i] = x & 15; hi[i] = x >> 4; }
}

/* every second byte only */
FN(Skip)(u32 n, u8 *p) { for (u32 i = 0; i < n; i += 2) p[i] = 0; }
/* an exit that is not linear in the index */
FN(Root)(u32 n, u8 *p) { for (u32 i = 0; i * i < n; i++) p[i] = 1; }
/* a call in the body */
__attribute__((noinline)) static void put(u8 *p, u32 i) { p[i] = (u8)(i >> 3); }
FN(Call)(u32 n, u8 *p) { for (u32 i = 0; i < n; i++) put(p, i); }
/* the last byte goes behind a buffer of `n` bytes */
FN(Over)(u32 n, u8 *p) { for (u32 i = 0; i <= n; i++) p[i] = 9; }
