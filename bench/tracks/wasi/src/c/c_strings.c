// string functions on the arguments
#include <stdio.h>
#include <string.h>
#include <ctype.h>
#include <stdlib.h>
int main(int argc, char **argv) {
  char buf[256];
  for (int i = 1; i < argc; i++) {
    const char *s = argv[i];
    size_t n = strlen(s);
    snprintf(buf, sizeof buf, "%s", s);
    for (char *p = buf; *p; p++) *p = (char)toupper((unsigned char)*p);
    printf("\"%s\": %zu bytes, upper \"%s\"", s, n, buf);
    const char *at = strstr(s, "an");
    printf(", first \"an\" at %ld", at ? (long)(at - s) : -1L);
    char *copy = strdup(s);
    int parts = 0;
    for (char *t = strtok(copy, ",;"); t; t = strtok(NULL, ",;")) parts++;
    free(copy);
    printf(", %d parts", parts);
    memmove(buf + 2, buf, n + 1);
    buf[0] = '>'; buf[1] = ' ';
    printf(", shifted \"%s\"", buf);
    printf(", reversed \"");
    for (size_t k = n; k > 0; k--) putchar(s[k - 1]);
    printf("\", compare with previous: %d\n", i > 1 ? (strcmp(argv[i - 1], s) > 0) - (strcmp(argv[i - 1], s) < 0) : 0);
  }
  printf("%d strings\n", argc - 1);
  return 0;
}
