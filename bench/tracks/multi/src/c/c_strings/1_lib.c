__attribute__((export_name("length"))) int length(const char *s) { int n = 0; while (s[n]) n++; return n; }
__attribute__((export_name("reverse"))) void reverse(char *s) {
  int n = length(s);
  for (int i = 0, j = n - 1; i < j; i++, j--) { char t = s[i]; s[i] = s[j]; s[j] = t; }
}
__attribute__((export_name("utoa"))) int utoa(unsigned x, char *out, unsigned base) {
  int n = 0;
  do { unsigned d = x % base; out[n++] = d < 10 ? '0' + d : 'a' + d - 10; x /= base; } while (x);
  out[n] = 0;
  reverse(out);
  return n;
}
__attribute__((export_name("atou"))) unsigned atou(const char *s, unsigned base) {
  unsigned x = 0;
  for (; *s; s++) { unsigned d = *s <= '9' ? *s - '0' : *s - 'a' + 10; x = x * base + d; }
  return x;
}
