// stat, access, unlink
#include <stdio.h>
#include <sys/stat.h>
#include <unistd.h>
#include <errno.h>
#include <string.h>
static void show(const char *name) {
  struct stat st;
  if (stat(name, &st) == 0)
    printf("%s: %s, %lld bytes\n", name, S_ISDIR(st.st_mode) ? "directory" : S_ISREG(st.st_mode) ? "file" : "other", (long long)st.st_size);
  else
    printf("%s: %s\n", name, strerror(errno));
}
int main(void) {
  show("data.txt");
  show("missing.txt");
  show(".");
  FILE *f = fopen("fresh.txt", "w");
  if (!f) { perror("fresh.txt"); return 1; }
  fputs("0123456789", f);
  fflush(f);
  struct stat st;
  if (fstat(fileno(f), &st) == 0) printf("fstat: %lld bytes\n", (long long)st.st_size);
  fclose(f);
  show("fresh.txt");
  printf("access(data.txt) = %d\n", access("data.txt", F_OK));
  if (unlink("fresh.txt") == 0) puts("unlinked fresh.txt"); else perror("unlink");
  show("fresh.txt");
  if (unlink("fresh.txt") != 0) printf("second unlink: %s\n", strerror(errno));
  return 0;
}
