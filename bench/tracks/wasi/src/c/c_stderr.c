// standard output and standard error, buffered and unbuffered
#include <stdio.h>
int main(int argc, char **argv) {
  setvbuf(stdout, NULL, _IONBF, 0);
  for (int i = 0; i < 4; i++) {
    fprintf(stdout, "out %d\n", i);
    fprintf(stderr, "err %d\n", i);
  }
  static char big[4096];
  setvbuf(stdout, big, _IOFBF, sizeof big);
  for (int i = 0; i < 300; i++) printf("buffered line %d\n", i);
  fflush(stdout);
  fputs("last words on stderr", stderr);
  return argc;
}
