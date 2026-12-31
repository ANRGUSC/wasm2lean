/* reviewer's own cases (review-wasm44), not for merging */
typedef unsigned char u8; typedef unsigned int u32;
#define FN(type, name) __attribute__((visibility("default"))) type cc2lean_##name
static void shift(u32 n, const u8 *p, u8 *q) { for (u32 i = 0; i < n; i++) q[i] = (u8)(p[i] + 100); }
static void plain(u32 n, const u8 *p, u8 *q) { for (u32 i = 0; i < n; i++) q[i] = p[i]; }
static void (*volatile way)(u32, const u8 *, u8 *);
FN(void, Route)(u8 kind, u32 n, const u8 *p, u8 *q) { way = kind ? shift : plain; way(n, p, q); }
/* the loop writes the mark in front of itself and so ends by its own store */
FN(u32, Chase)(u8 *p) { u32 i = 0; while (p[i] != 7) { p[i + 1] = 7; i++; } return i; }
/* index of the second 7 */
FN(u32, Second)(const u8 *p) { u32 i = 0; while (p[i] != 7) i++; i++; while (p[i] != 7) i++; return i; }
/* a text that the function changes before it uses it */
static volatile u8 badge[6] = {'H', 'a', 'r', 'b', 'o', 'r'};
FN(void, Badge)(u32 n, u8 *p) { badge[0] = 'h'; for (u32 i = 0; i < 6; i++) p[i] = badge[i]; for (u32 i = 6; i < n; i++) p[i] = 0x3D; }
/* rounding up to 8, then a fill */
FN(u32, Round)(u32 n, u8 *p) { for (u32 i = 0; i < n; i++) p[i] = 0x11; return (n + 7) & ~7u; }
