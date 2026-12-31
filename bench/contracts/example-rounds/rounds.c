/* Loops that repeat a step on 64-bit words until a test on the state succeeds, for bench/test_rounds.py.  The number of rounds depends on the data;
   only the precondition says that it is small.
   clang -Os -fno-builtin --target=wasm32 -c rounds.c -o rounds.o; wasm-ld --no-entry --gc-sections --strip-debug --export-dynamic
   --export=__heap_base rounds.o -o rounds.wasm */
typedef unsigned char u8;
typedef unsigned int u32;
typedef unsigned long long u64;
#define FN(type, name) __attribute__((visibility("default"))) type cc2lean_##name

static u64 get(const u8 *p) { u64 x; __builtin_memcpy(&x, p, 8); return x; }
static void put(u8 *p, u64 x) { __builtin_memcpy(p, &x, 8); }

/* A savings account: a year adds interest (1/128 and 1/512 of the balance, each rounded down) and the yearly deposit.  Years until the balance is no
   longer below 10^15. */
FN(u32, Years)(u8 *balance, const u8 *deposit) {
    u64 b = get(balance), d = get(deposit);
    u32 n = 0;
    do { b += (b >> 7) + (b >> 9) + d; n++; } while (b < 1000000000000000ull);
    put(balance, b);
    return n;
}
/* A clock that keeps whole seconds and a 64-bit fraction of a second: ticks of one period until the deadline has come.  The fraction carries. */
FN(u32, Ticks)(u8 *now, const u8 *period) {
    u64 f = get(now), s = get(now + 8), pf = get(period), ps = get(period + 8);
    u32 n = 0;
    do { u64 g = f + pf; if (g < f) s++; f = g; s += ps; n++; } while (s < 1700000000);
    put(now, f); put(now + 8, s);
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
