struct shape;
struct vtable { int (*area)(const struct shape *); int (*perimeter)(const struct shape *); void (*scale)(struct shape *, int); };
struct shape { const struct vtable *vt; int a, b; };
__attribute__((import_module("shapes"), import_name("make"))) struct shape *make(int kind, int a, int b);
/* the methods live in the other instance; every call below is an indirect call into it */
__attribute__((export_name("total"))) int total(int n, int k) {
  int s = 0;
  for (int i = 0; i < n; i++) {
    struct shape *p = make(i & 1, i + 1, i + 2);
    p->vt->scale(p, k);
    s += p->vt->area(p) * 3 + p->vt->perimeter(p);
  }
  return s;
}
