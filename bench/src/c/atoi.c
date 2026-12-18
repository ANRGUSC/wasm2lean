// @export parse_uint(str:9)
// @export parse_hex(str:8)
unsigned parse_uint(const char *s) { unsigned v = 0; while (*s >= '0' && *s <= '9') { v = v * 10 + (*s - '0'); s++; } return v; }
unsigned parse_hex(const char *s) {
  unsigned v = 0;
  for (;; s++) {
    char c = *s; unsigned d;
    if (c >= '0' && c <= '9') d = c - '0'; else if (c >= 'a' && c <= 'f') d = c - 'a' + 10; else if (c >= 'A' && c <= 'F') d = c - 'A' + 10; else break;
    v = (v << 4) | d;
  }
  return v;
}
