// ways to stop: return, exit, _Exit, abort, an atexit handler
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static void bye(void) { puts("atexit handler ran"); }
int main(int argc, char **argv) {
  atexit(bye);
  const char *how = argc > 1 ? argv[1] : "return";
  int code = argc > 2 ? atoi(argv[2]) : 0;
  printf("stopping by %s with %d\n", how, code);
  if (strcmp(how, "exit") == 0) exit(code);
  if (strcmp(how, "_Exit") == 0) { fflush(stdout); _Exit(code); }
  if (strcmp(how, "abort") == 0) { fflush(stdout); abort(); }
  return code;
}
