// @build wasi
#include <stdio.h>
#include <unistd.h>
__attribute__((import_module("sum"), import_name("update"))) void update(unsigned byte);
__attribute__((import_module("sum"), import_name("value"))) unsigned value(void);
__attribute__((import_module("sum"), import_name("count"))) unsigned count(void);
int main(int argc, char **argv) {
  unsigned char buf[64];
  long n;
  for (int i = 1; i < argc; i++) for (char *p = argv[i]; *p; p++) update((unsigned char)*p);
  while ((n = read(0, buf, sizeof buf)) > 0) for (long i = 0; i < n; i++) update(buf[i]);
  printf("adler32 %08x over %u bytes\n", value(), count());
  return count() == 0;
}
