/* Space from a pool handed out through a pointer that is installed at run time, and copies whose length is the smaller of two inputs,
   for bench/test_blocks.py: Clip, Frame, Slide (with a bound) and Hook (two of its three ways) can be proved for all lengths at once,
   the rest is there to be refused.
   clang -Os -fno-builtin --target=wasm32 -c blocks.c -o blocks.o; wasm-ld --no-entry --gc-sections --strip-debug --export-dynamic
   --export=__heap_base blocks.o -o blocks.wasm */
typedef unsigned char u8;
typedef unsigned int u32;
#define FN(type, name) __attribute__((visibility("default"))) type cc2lean_##name

static u8 pool[4096];
static u32 top; /* bytes of the pool that are handed out */
static u8 *from_pool(u32 n) { u8 *p = pool + top; top += (n + 3) & ~3u; return p; }
static u8 *refuse(u32 n) { (void)n; return 0; }
static u8 *(*volatile source)(u32); /* where space comes from */

/* The first min(n, room) bytes of msg go to out by way of fresh space; the rest of out stays. Returns how many, or all ones without space. */
FN(u32, Clip)(u8 dry, u32 n, u32 room, const u8 *msg, u8 *out) {
    top = 0;
    source = dry ? refuse : from_pool;
    u32 k = n < room ? n : room;
    u8 *t = source(k);
    if (!t) return ~0u;
    for (u32 i = 0; i < k; i++) t[i] = msg[i];
    for (u32 i = 0; i < k; i++) out[i] = t[i];
    return k;
}

/* A record: two bytes of length (low byte first), kept in static memory until the text is copied, then the text. */
static volatile struct { u32 length; u32 records; } book; /* volatile: the stores and the loads stay in the code */
FN(void, Frame)(u32 n, const u8 *msg, u8 *out) {
    book.length = n;
    book.records++;
    for (u32 i = 0; i < n; i++) out[2 + i] = msg[i];
    out[0] = (u8)book.length;
    out[1] = (u8)(book.length >> 8);
}

/* n bytes move up by d places inside one buffer, lowest byte first: the right result only if the two parts do not overlap */
FN(void, Slide)(u32 n, u32 d, u8 *p) { for (u32 i = 0; i < n; i++) p[d + i] = p[i]; }

/* one of three operations through the pointer */
static void keep(u32 n, u8 *p) { (void)n; (void)p; }
static void wipe(u32 n, u8 *p) { for (u32 i = 0; i < n; i++) p[i] = 0; }
static void mark(u32 n, u8 *p) { if (n) p[0] ^= 0x80; }
static void (*volatile hook)(u32, u8 *);
FN(void, Hook)(u8 which, u32 n, u8 *p) {
    hook = which == 0 ? keep : which == 1 ? wipe : mark;
    hook(n, p);
}

/* a call through the table at a place that the caller names: almost every place is no function of this type */
FN(void, Run)(u32 place, u32 n, u8 *p) { ((void (*)(u32, u8 *))place)(n, p); }
