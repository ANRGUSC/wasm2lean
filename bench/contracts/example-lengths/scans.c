/* Loops that end on data, calls through a table and a constant text, for bench/test_loops.py.
   clang -Os -fno-builtin --target=wasm32 -c scans.c -o scans.o; wasm-ld --no-entry --gc-sections --strip-debug --export-dynamic
   --export=__heap_base scans.o -o scans.wasm */
typedef unsigned char u8;
typedef unsigned int u32;
#define FN(type, name) __attribute__((visibility("default"))) type cc2lean_##name

/* the length of the first line, whose end mark is known to be there */
FN(u32, Line)(const u8 *p) { u32 i = 0; while (p[i] != 10) i++; return i; }
/* the first line without its end mark; the rest of `out` stays */
FN(void, Head)(const u8 *p, u8 *out) { for (u32 i = 0; p[i] != 10; i++) out[i] = p[i]; }
/* one of two operations on every byte, called through a pointer in memory */
static void up(u32 n, u8 *p) { for (u32 i = 0; i < n; i++) p[i] = (u8)(p[i] + 3); }
static void clear(u32 n, u8 *p) { for (u32 i = 0; i < n; i++) p[i] = 0xA5; }
static void (*volatile what)(u32, u8 *);
FN(void, Apply)(u8 mode, u32 n, u8 *p) { what = mode ? up : clear; what(n, p); }
/* a constant title of five bytes, then dashes */
FN(void, Title)(u32 n, u8 *p) {
    static const u8 title[5] = "Total";
    for (u32 i = 0; i < 5; i++) p[i] = title[i];
    for (u32 i = 5; i < n; i++) p[i] = '-';
}
/* `p` with its first `k` bytes from `q`, put together in a static buffer */
static u8 desk[3000];
FN(void, Overlay)(u32 n, u32 k, const u8 *p, const u8 *q, u8 *out) {
    for (u32 i = 0; i < n; i++) desk[i] = p[i];
    for (u32 i = 0; i < k; i++) desk[i] = q[i];
    for (u32 i = 0; i < n; i++) out[i] = desk[i];
}
/* any of two end marks: not covered */
FN(u32, Either)(const u8 *p) { u32 i = 0; while (p[i] != 10 && p[i] != 13) i++; return i; }
