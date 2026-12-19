// hello: arguments, one line per argument
#include <stdio.h>
int main(int argc, char **argv) {
  printf("hello, wasi\n");
  printf("%d argument%s\n", argc - 1, argc == 2 ? "" : "s");
  for (int i = 1; i < argc; i++) printf("  [%d] \"%s\"\n", i, argv[i]);
  return 0;
}
