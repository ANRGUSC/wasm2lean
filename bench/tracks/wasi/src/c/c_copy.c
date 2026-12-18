// copy a file; a missing source is an error with exit code 1
#include <stdio.h>
#include <string.h>
#include <errno.h>
int main(int argc, char **argv) {
  if (argc != 3) { fprintf(stderr, "usage: copy SRC DST\n"); return 64; }
  FILE *in = fopen(argv[1], "rb");
  if (!in) { fprintf(stderr, "copy: cannot open %s: %s\n", argv[1], strerror(errno)); return 1; }
  FILE *out = fopen(argv[2], "wb");
  if (!out) { fprintf(stderr, "copy: cannot create %s: %s\n", argv[2], strerror(errno)); fclose(in); return 1; }
  char buf[100];
  size_t n, total = 0;
  while ((n = fread(buf, 1, sizeof buf, in)) > 0) {
    if (fwrite(buf, 1, n, out) != n) { perror("write"); return 1; }
    total += n;
  }
  fclose(in);
  fclose(out);
  printf("copied %zu bytes from %s to %s\n", total, argv[1], argv[2]);
  return 0;
}
