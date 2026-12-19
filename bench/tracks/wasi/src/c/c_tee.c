// tee: standard input to standard output and to a file (-a appends)
#include <stdio.h>
#include <string.h>
int main(int argc, char **argv) {
  int app = argc > 1 && strcmp(argv[1], "-a") == 0;
  const char *name = argc > 1 + app ? argv[1 + app] : "tee.out";
  FILE *f = fopen(name, app ? "a" : "w");
  if (!f) { perror(name); return 1; }
  char buf[64];
  size_t n, total = 0;
  while ((n = fread(buf, 1, sizeof buf, stdin)) > 0) {
    fwrite(buf, 1, n, stdout);
    fwrite(buf, 1, n, f);
    total += n;
  }
  fclose(f);
  fprintf(stderr, "%zu bytes\n", total);
  return 0;
}
