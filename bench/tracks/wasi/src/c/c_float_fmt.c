// floating point: parsing and printing
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
int main(int argc, char **argv) {
  double xs[] = {0.0, -0.0, 1.0, 0.1, 1.0 / 3.0, 2.5e-10, 6.02214076e23, 123456789.125, 1e300 * 1e10, -1.0 / 0.0};
  for (unsigned i = 0; i < sizeof xs / sizeof *xs; i++)
    printf("%g | %.3f | %e | %a\n", xs[i], xs[i], xs[i], xs[i]);
  printf("nan prints as %f\n", fabs(0.0 / 0.0 * 0.0 + sqrt(-1.0)));
  for (int i = 1; i < argc; i++) {
    char *end;
    double v = strtod(argv[i], &end);
    printf("%s -> %.17g (rest \"%s\"), sqrt %.6f, floor %.0f, as float %.9g\n", argv[i], v, end, sqrt(fabs(v)), floor(v), (double)(float)v);
  }
  float f = 16777216.0f;
  printf("float: %.1f + 1 = %.1f\n", (double)f, (double)(f + 1.0f));
  printf("long long from double: %lld\n", (long long)1e15 + (long long)-2.75);
  return 0;
}
