// sieve of Eratosthenes up to the argument (default 20000)
#include <stdio.h>
#include <stdlib.h>
int main(int argc, char **argv) {
  int n = argc > 1 ? atoi(argv[1]) : 20000;
  if (n < 2 || n > 2000000) { fprintf(stderr, "out of range\n"); return 1; }
  unsigned char *comp = calloc((size_t)n + 1, 1);
  int count = 0, last = 0;
  for (int i = 2; i <= n; i++) {
    if (comp[i]) continue;
    count++; last = i;
    if (count <= 10 || count % 500 == 0) printf("prime #%d = %d\n", count, i);
    for (long long j = (long long)i * i; j <= n; j += i) comp[j] = 1;
  }
  printf("%d primes up to %d, the largest is %d\n", count, n, last);
  free(comp);
  return 0;
}
