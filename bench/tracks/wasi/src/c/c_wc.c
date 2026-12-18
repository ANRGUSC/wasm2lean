// wc: lines, words, bytes of standard input
#include <stdio.h>
#include <ctype.h>
int main(void) {
  unsigned long lines = 0, words = 0, bytes = 0;
  int c, in_word = 0;
  while ((c = getchar()) != EOF) {
    bytes++;
    if (c == '\n') lines++;
    if (isspace(c)) in_word = 0;
    else if (!in_word) { in_word = 1; words++; }
  }
  printf("%7lu %7lu %7lu\n", lines, words, bytes);
  return 0;
}
