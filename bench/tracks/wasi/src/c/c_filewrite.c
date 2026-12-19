// write a file, append to it, read it back
#include <stdio.h>
#include <string.h>
int main(int argc, char **argv) {
  const char *name = argc > 1 ? argv[1] : "notes.txt";
  FILE *f = fopen(name, "w");
  if (!f) { perror("create"); return 1; }
  for (int i = 1; i <= 5; i++) fprintf(f, "line %d of the file\n", i);
  if (fclose(f)) { perror("close"); return 1; }
  f = fopen(name, "a");
  if (!f) { perror("append"); return 1; }
  fputs("appended line\n", f);
  fclose(f);
  f = fopen(name, "r");
  if (!f) { perror("open"); return 1; }
  char line[64];
  int n = 0;
  size_t total = 0;
  while (fgets(line, sizeof line, f)) { n++; total += strlen(line); printf("%2d: %s", n, line); }
  fclose(f);
  printf("%d lines, %zu bytes\n", n, total);
  return 0;
}
