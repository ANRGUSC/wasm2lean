__attribute__((import_module("lib"), import_name("length"))) int length(const char *s);
__attribute__((import_module("lib"), import_name("reverse"))) void reverse(char *s);
__attribute__((import_module("lib"), import_name("utoa"))) int utoa(unsigned x, char *out, unsigned base);
__attribute__((import_module("lib"), import_name("atou"))) unsigned atou(const char *s, unsigned base);
static char buf[80];
__attribute__((export_name("digits"))) int digits(unsigned x, unsigned base) { return utoa(x, buf, base); }
__attribute__((export_name("roundtrip"))) unsigned roundtrip(unsigned x, unsigned base) { utoa(x, buf, base); return atou(buf, base); }
__attribute__((export_name("mirror"))) unsigned mirror(unsigned x) { utoa(x, buf, 10); reverse(buf); return atou(buf, 10); }
__attribute__((export_name("hash"))) unsigned hash(unsigned x, unsigned base) {
  int n = utoa(x, buf, base);
  unsigned h = 5381;
  for (int i = 0; i < n; i++) h = h * 33 + (unsigned char)buf[i];
  return h + length(buf);
}
