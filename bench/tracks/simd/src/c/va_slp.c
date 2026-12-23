// @export add4(ptr:16,ptr:16,ptr:16)
// @export butterfly(ptr:32)
// @export swap_blocks(ptr:16,ptr:16)
struct v4 { int x, y, z, w; };
void add4(const struct v4 *restrict a, const struct v4 *restrict b, struct v4 *restrict o) { o->x = a->x + b->x; o->y = a->y + b->y; o->z = a->z + b->z; o->w = a->w + b->w; }
void butterfly(int *p) { int a[4], b[4]; for (int i = 0; i < 4; i++) { a[i] = p[i] + p[i + 4]; b[i] = p[i] - p[i + 4]; } for (int i = 0; i < 4; i++) { p[i] = a[i]; p[i + 4] = b[i]; } }
void swap_blocks(struct v4 *a, struct v4 *b) { struct v4 t = *a; *a = *b; *b = t; }
