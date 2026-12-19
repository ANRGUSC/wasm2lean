// hexdump of standard input, 16 bytes per row
#include <stdio.h>
int main(void) {
  unsigned char row[16];
  size_t n, off = 0;
  while ((n = fread(row, 1, sizeof row, stdin)) > 0) {
    printf("%08zx ", off);
    for (size_t i = 0; i < 16; i++) {
      if (i < n) printf(" %02x", row[i]); else printf("   ");
      if (i == 7) putchar(' ');
    }
    printf("  |");
    for (size_t i = 0; i < n; i++) putchar(row[i] >= 32 && row[i] < 127 ? row[i] : '.');
    printf("|\n");
    off += n;
  }
  printf("%08zx\n", off);
  return 0;
}
