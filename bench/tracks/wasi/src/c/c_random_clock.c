// clocks and random numbers: only what must hold on every host is printed
#include <stdio.h>
#include <stdlib.h>
#include <time.h>
#include <unistd.h>
int main(void) {
  struct timespec a, b;
  clock_gettime(CLOCK_MONOTONIC, &a);
  volatile unsigned x = 0;
  for (unsigned i = 0; i < 100000; i++) x += i * i;
  clock_gettime(CLOCK_MONOTONIC, &b);
  int forward = b.tv_sec > a.tv_sec || (b.tv_sec == a.tv_sec && b.tv_nsec >= a.tv_nsec);
  printf("monotonic clock goes forward: %s\n", forward ? "yes" : "no");
  time_t now = time(NULL);
  printf("the year is after 2020: %s\n", now > 1577836800 ? "yes" : "no");
  unsigned char buf[64];
  int ok = getentropy(buf, sizeof buf) == 0;
  int distinct = 0, seen[256] = {0};
  for (unsigned i = 0; i < sizeof buf; i++) if (!seen[buf[i]]++) distinct++;
  printf("getentropy: %s, more than 8 distinct bytes in 64: %s\n", ok ? "ok" : "failed", distinct > 8 ? "yes" : "no");
  struct timespec res;
  printf("clock_getres: %d\n", clock_getres(CLOCK_REALTIME, &res));
  printf("checksum %u\n", x);
  return 0;
}
