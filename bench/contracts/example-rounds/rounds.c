/* Loops that repeat a step on 64-bit words until a test on the state succeeds, for bench/test_rounds.py.  The number of rounds depends on the data;
   only the precondition says that it is small.
   clang -Os -fno-builtin --target=wasm32 -c rounds.c -o rounds.o; wasm-ld --no-entry --gc-sections --strip-debug --export-dynamic
   --export=__heap_base rounds.o -o rounds.wasm */
typedef unsigned char u8;
typedef unsigned int u32;
typedef unsigned long long u64;
#define FN(type, name) __attribute__((visibility("default"))) type cc2lean_##name

/* the high word of a product of two 64-bit words, from four products of halves */
static u64 high(u64 a, u64 b) {
    u64 p = (a & 0xffffffff) * (b & 0xffffffff), q = (a >> 32) * (b & 0xffffffff), r = (a & 0xffffffff) * (b >> 32);
    u64 m = q + r, c = m < q;
    u64 l = p + (m << 32), d = l < p;
    return (a >> 32) * (b >> 32) + (m >> 32) + (c << 32) + d;
}
static u64 get(const u8 *p) { u64 x; __builtin_memcpy(&x, p, 8); return x; }
static void put(u8 *p, u64 x) { __builtin_memcpy(p, &x, 8); }

/* A savings account: a year adds interest (a fraction of 2^64) and the yearly deposit.  Years until the balance is no longer below 10^15. */
FN(u32, Years)(u8 *balance, const u8 *deposit) {
    u64 b = get(balance), d = get(deposit);
    u32 n = 0;
    do { b += high(b, 0x0f5c28f5c28f5c29ull) + d; n++; } while (b < 1000000000000000ull);
    put(balance, b);
    return n;
}
/* A tank that loses a share and a fixed amount each hour until less than the mark is left; the state is written every hour, and the result names the
   level at the end by one of eight signs. */
FN(u32, Tank)(u8 *level) {
    static const u8 sign[8] = "ebdlmhgf";
    u64 v = get(level);
    while (v >> 45) { v -= (v >> 3) + 77; put(level, v); }
    return sign[(v & 0xffffffffffff) >> 42];
}
