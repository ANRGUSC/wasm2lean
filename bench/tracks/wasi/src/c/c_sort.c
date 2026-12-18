// sort the lines of standard input (growing buffers, qsort); -r reverses
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static int rev = 0;
static int cmp(const void *a, const void *b) {
  int c = strcmp(*(char *const *)a, *(char *const *)b);
  return rev ? -c : c;
}
int main(int argc, char **argv) {
  if (argc > 1 && strcmp(argv[1], "-r") == 0) rev = 1;
  size_t cap = 4, n = 0;
  char **lines = malloc(cap * sizeof *lines);
  size_t lcap = 8, len = 0;
  char *cur = malloc(lcap);
  int c;
  while ((c = getchar()) != EOF) {
    if (c == '\n') {
      cur[len] = 0;
      if (n == cap) { cap *= 2; lines = realloc(lines, cap * sizeof *lines); }
      lines[n++] = cur;
      lcap = 8; len = 0; cur = malloc(lcap);
    } else {
      if (len + 2 > lcap) { lcap *= 2; cur = realloc(cur, lcap); }
      cur[len++] = (char)c;
    }
  }
  if (len) { cur[len] = 0; lines[n++] = cur; } else free(cur);
  qsort(lines, n, sizeof *lines, cmp);
  for (size_t i = 0; i < n; i++) { puts(lines[i]); free(lines[i]); }
  free(lines);
  fprintf(stderr, "%zu lines\n", n);
  return 0;
}
