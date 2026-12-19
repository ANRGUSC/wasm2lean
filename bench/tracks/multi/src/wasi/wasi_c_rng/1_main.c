// @build wasi
#include <stdio.h>
#include <stdlib.h>
__attribute__((import_module("rng"), import_name("seed"))) void seed(unsigned x);
__attribute__((import_module("rng"), import_name("next"))) unsigned long long next(void);
int main(int argc, char **argv) {
  int n = argc > 1 ? atoi(argv[1]) : 3;
  const char *e = getenv("SEED");
  if (e) seed((unsigned)strtoul(e, 0, 10));
  int hist[6] = {0};
  for (int i = 0; i < n; i++) { unsigned long long v = next(); hist[v % 6]++; if (i < 4) printf("%016llx\n", v); }
  for (int i = 0; i < 6; i++) printf("%d%c", hist[i], i == 5 ? '\n' : ' ');
  if (n < 0) { fprintf(stderr, "negative count\n"); return 2; }
  return 0;
}
