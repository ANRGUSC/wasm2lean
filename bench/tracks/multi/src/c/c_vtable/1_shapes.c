struct shape;
struct vtable { int (*area)(const struct shape *); int (*perimeter)(const struct shape *); void (*scale)(struct shape *, int); };
struct shape { const struct vtable *vt; int a, b; };
static int rect_area(const struct shape *s) { return s->a * s->b; }
static int rect_perimeter(const struct shape *s) { return 2 * (s->a + s->b); }
static void rect_scale(struct shape *s, int k) { s->a *= k; s->b *= k; }
static int sq_area(const struct shape *s) { return s->a * s->a; }
static int sq_perimeter(const struct shape *s) { return 4 * s->a; }
static void sq_scale(struct shape *s, int k) { s->a *= k; }
static const struct vtable rect_vt = { rect_area, rect_perimeter, rect_scale };
static const struct vtable sq_vt = { sq_area, sq_perimeter, sq_scale };
static struct shape pool[16];
static int used;
__attribute__((export_name("make"))) struct shape *make(int kind, int a, int b) {
  if (used == 16) __builtin_trap();
  struct shape *s = &pool[used++];
  s->vt = kind ? &sq_vt : &rect_vt; s->a = a; s->b = b;
  return s;
}
