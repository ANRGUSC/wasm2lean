// cat with raw descriptors: read(0) in small pieces, write(1)
#include <unistd.h>
int main(void) {
  char buf[37];
  for (;;) {
    ssize_t n = read(0, buf, sizeof buf);
    if (n < 0) return 1;
    if (n == 0) break;
    ssize_t off = 0;
    while (off < n) {
      ssize_t w = write(1, buf + off, (size_t)(n - off));
      if (w <= 0) return 2;
      off += w;
    }
  }
  return 0;
}
