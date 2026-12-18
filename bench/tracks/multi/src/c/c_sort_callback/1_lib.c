typedef int (*cmp_t)(int, int);
static int scratch[64];
__attribute__((export_name("sort"))) void sort(int *a, int n, cmp_t lt) {
  for (int i = 1; i < n; i++) {
    int x = a[i], j = i;
    while (j > 0 && lt(x, a[j - 1])) { a[j] = a[j - 1]; j--; }
    a[j] = x;
  }
}
__attribute__((export_name("scratch"))) int *get_scratch(void) { return scratch; }
