// matrices of doubles on the heap: product, trace, a few entries
#include <stdio.h>
#include <stdlib.h>
static double *mk(int n) { return malloc((size_t)(n * n) * sizeof(double)); }
int main(int argc, char **argv) {
  int n = argc > 1 ? atoi(argv[1]) : 12;
  if (n < 1 || n > 64) return 1;
  double *a = mk(n), *b = mk(n), *c = mk(n);
  for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) {
    a[i * n + j] = 1.0 / (i + j + 1);
    b[i * n + j] = (i == j) ? 2.0 : ((i + j) % 3 - 1) * 0.25;
  }
  for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) {
    double s = 0;
    for (int k = 0; k < n; k++) s += a[i * n + k] * b[k * n + j];
    c[i * n + j] = s;
  }
  double tr = 0, fro = 0;
  for (int i = 0; i < n; i++) tr += c[i * n + i];
  for (int i = 0; i < n * n; i++) fro += c[i] * c[i];
  printf("n = %d, trace = %.9f, squared norm = %.9f\n", n, tr, fro);
  for (int i = 0; i < n && i < 4; i++) {
    for (int j = 0; j < n && j < 4; j++) printf("%10.5f", c[i * n + j]);
    printf("\n");
  }
  free(a); free(b); free(c);
  return 0;
}
