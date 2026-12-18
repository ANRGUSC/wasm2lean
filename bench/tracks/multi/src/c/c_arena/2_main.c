__attribute__((import_module("arena"), import_name("alloc"))) void *alloc(unsigned n);
__attribute__((import_module("arena"), import_name("reset"))) void reset(void);
__attribute__((import_module("arena"), import_name("in_use"))) unsigned in_use(void);
struct node { int v; struct node *next; };
static struct node *cons(int v, struct node *t) { struct node *n = alloc(sizeof *n); n->v = v; n->next = t; return n; }
static struct node *rev(struct node *l) { struct node *r = 0; while (l) { struct node *n = l->next; l->next = r; r = l; l = n; } return r; }
__attribute__((export_name("build"))) int build(int n) {
  struct node *l = 0;
  for (int i = 1; i <= n; i++) l = cons(i * i, l);
  l = rev(l);
  int h = 0, k = 0;
  for (struct node *p = l; p; p = p->next) h = h * 7 + p->v + k++;
  return h + (int)in_use();
}
__attribute__((export_name("twice"))) int twice(int n) { int a = build(n); reset(); return a - build(n); }
