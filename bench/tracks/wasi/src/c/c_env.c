// environment: getenv for the names given as arguments, then all variables sorted
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
extern char **environ;
static int cmp(const void *a, const void *b) { return strcmp(*(char *const *)a, *(char *const *)b); }
int main(int argc, char **argv) {
  for (int i = 1; i < argc; i++) {
    const char *v = getenv(argv[i]);
    if (v) printf("%s is \"%s\" (%zu bytes)\n", argv[i], v, strlen(v));
    else printf("%s is not set\n", argv[i]);
  }
  int n = 0;
  while (environ && environ[n]) n++;
  char **copy = malloc((size_t)(n + 1) * sizeof *copy);
  for (int i = 0; i < n; i++) copy[i] = environ[i];
  qsort(copy, (size_t)n, sizeof *copy, cmp);
  printf("%d variables\n", n);
  for (int i = 0; i < n; i++) puts(copy[i]);
  free(copy);
  return n;
}
