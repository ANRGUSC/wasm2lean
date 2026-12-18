// @export manhattan(small:8,small:8)
// @export sum_fields(small:96,u8)
// @export scale_pt(ptr:8,i32)
struct pt { int x, y; };
struct rec { int id; short w; unsigned char flag; unsigned char pad; int val; };
static int iabs(int v) { return v < 0 ? -v : v; }
int manhattan(const struct pt *a, const struct pt *b) { return iabs(a->x - b->x) + iabs(a->y - b->y); }
int sum_fields(const struct rec *r, int n) { int s = 0; for (int i = 0; i < n; i++) { s += r[i].id + r[i].w; if (r[i].flag & 1) s += r[i].val; } return s; }
void scale_pt(struct pt *p, int k) { p->x *= k; p->y *= k; }
