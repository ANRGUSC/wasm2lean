// directories: mkdir, a file inside, rename, list, remove
#include <stdio.h>
#include <string.h>
#include <stdlib.h>
#include <errno.h>
#include <dirent.h>
#include <sys/stat.h>
#include <unistd.h>
static int cmp(const void *a, const void *b) { return strcmp(*(char *const *)a, *(char *const *)b); }
static void list(const char *d) {
  DIR *dir = opendir(d);
  if (!dir) { printf("opendir %s: %s\n", d, strerror(errno)); return; }
  char *names[32]; int n = 0;
  struct dirent *e;
  while ((e = readdir(dir)) && n < 32)
    if (strcmp(e->d_name, ".") && strcmp(e->d_name, "..")) names[n++] = strdup(e->d_name);
  closedir(dir);
  qsort(names, (size_t)n, sizeof *names, cmp);
  printf("%s:", d);
  for (int i = 0; i < n; i++) { printf(" %s", names[i]); free(names[i]); }
  printf("\n");
}
int main(void) {
  if (mkdir("sub", 0755) != 0) { printf("mkdir: %s\n", strerror(errno)); return 1; }
  FILE *f = fopen("sub/a.txt", "w");
  if (!f) { printf("create: %s\n", strerror(errno)); return 1; }
  fputs("inside\n", f); fclose(f);
  list("sub");
  if (rename("sub/a.txt", "sub/b.txt") != 0) printf("rename: %s\n", strerror(errno));
  list("sub");
  list(".");
  if (rmdir("sub") != 0) printf("rmdir of a non-empty directory: refused\n");
  unlink("sub/b.txt");
  if (rmdir("sub") == 0) printf("rmdir: done\n");
  list(".");
  return 0;
}
