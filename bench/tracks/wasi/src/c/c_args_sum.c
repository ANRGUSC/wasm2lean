// sum of the integer arguments; a bad argument is reported on stderr and gives exit code 2
#include <stdio.h>
#include <stdlib.h>
#include <errno.h>
int main(int argc, char **argv) {
  long long sum = 0;
  int bad = 0;
  for (int i = 1; i < argc; i++) {
    char *end;
    errno = 0;
    long long v = strtoll(argv[i], &end, 0);
    if (errno || *end || end == argv[i]) { fprintf(stderr, "not a number: %s\n", argv[i]); bad++; continue; }
    sum += v;
  }
  printf("sum = %lld (0x%llx)\n", sum, (unsigned long long)sum);
  return bad ? 2 : (int)(sum & 0x3f);
}
