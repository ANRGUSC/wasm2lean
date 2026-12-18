// rot13 filter, character by character
#include <stdio.h>
int main(void) {
  int c;
  while ((c = getchar()) != EOF) {
    if (c >= 'a' && c <= 'z') c = 'a' + (c - 'a' + 13) % 26;
    else if (c >= 'A' && c <= 'Z') c = 'A' + (c - 'A' + 13) % 26;
    putchar(c);
  }
  return ferror(stdin) ? 1 : 0;
}
