typedef int (*cmp_t)(int, int);
__attribute__((import_module("lib"), import_name("sort"))) void sort(int *a, int n, cmp_t lt);
__attribute__((import_module("lib"), import_name("scratch"))) int *scratch(void);
static int desc(int a, int b) { return a > b; }
static int asc(int a, int b) { return a < b; }
static int by_low_nibble(int a, int b) { return (a & 15) < (b & 15); }
static int buf[64];
__attribute__((export_name("run"))) int run(int n, int seed, int order) {
  int *s = scratch();
  if (n > 64) n = 64;
  for (int i = 0; i < n; i++) { seed = seed * 1103515245 + 12345; buf[i] = (seed >> 16) & 0xff; s[i] = buf[i]; }
  sort(buf, n, order == 0 ? asc : order == 1 ? desc : by_low_nibble);
  int h = 0;
  for (int i = 0; i < n; i++) h = h * 31 + buf[i] + s[i];
  return h;
}
__attribute__((export_name("sorted"))) int sorted(int n, int seed) {
  run(n, seed, 0);
  for (int i = 1; i < n && i < 64; i++) if (buf[i - 1] > buf[i]) return 0;
  return 1;
}
