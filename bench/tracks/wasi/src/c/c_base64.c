// base64: encode standard input, or decode with -d
#include <stdio.h>
#include <string.h>
static const char T[] = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
static int val(int c) { const char *p = strchr(T, c); return (p && c) ? (int)(p - T) : -1; }
int main(int argc, char **argv) {
  if (argc > 1 && strcmp(argv[1], "-d") == 0) {
    int c, acc = 0, bits = 0, bad = 0;
    while ((c = getchar()) != EOF) {
      if (c == '=' || c == '\n') continue;
      int v = val(c);
      if (v < 0) { bad++; continue; }
      acc = (acc << 6) | v; bits += 6;
      if (bits >= 8) { bits -= 8; putchar((acc >> bits) & 0xff); }
    }
    if (bad) { fprintf(stderr, "%d invalid characters skipped\n", bad); return 1; }
    return 0;
  }
  unsigned char in[3];
  size_t n, col = 0;
  while ((n = fread(in, 1, 3, stdin)) > 0) {
    unsigned v = (unsigned)in[0] << 16 | (n > 1 ? (unsigned)in[1] << 8 : 0) | (n > 2 ? in[2] : 0);
    putchar(T[v >> 18]); putchar(T[(v >> 12) & 63]);
    putchar(n > 1 ? T[(v >> 6) & 63] : '='); putchar(n > 2 ? T[v & 63] : '=');
    col += 4;
    if (col >= 60) { putchar('\n'); col = 0; }
  }
  if (col) putchar('\n');
  return 0;
}
