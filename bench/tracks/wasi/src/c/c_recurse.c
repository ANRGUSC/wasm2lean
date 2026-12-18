// recursion: Ackermann, a deep chain, mutual recursion
#include <stdio.h>
#include <stdlib.h>
static unsigned ack(unsigned m, unsigned n) { return m == 0 ? n + 1 : n == 0 ? ack(m - 1, 1) : ack(m - 1, ack(m, n - 1)); }
static unsigned long depth(unsigned n, unsigned long acc) { volatile char pad[48]; pad[0] = (char)n; return n == 0 ? acc : depth(n - 1, acc + n + (unsigned long)pad[0] * 0) ; }
static int is_odd(unsigned n);
static int is_even(unsigned n) { return n == 0 ? 1 : is_odd(n - 1); }
static int is_odd(unsigned n) { return n == 0 ? 0 : is_even(n - 1); }
int main(int argc, char **argv) {
  unsigned d = argc > 1 ? (unsigned)atoi(argv[1]) : 2000;
  printf("ack(2,3) = %u, ack(3,3) = %u\n", ack(2, 3), ack(3, 3));
  printf("sum by recursion to depth %u: %lu\n", d, depth(d, 0));
  printf("%u is %s\n", d + 1, is_even(d + 1) ? "even" : "odd");
  return 0;
}
