__attribute__((import_module("crc"), import_name("crc32"))) unsigned crc32(const unsigned char *p, unsigned n);
__attribute__((import_module("codec"), import_name("encode"))) unsigned encode(const unsigned char *in, unsigned n, unsigned char *out);
__attribute__((import_module("codec"), import_name("decode"))) unsigned decode(const unsigned char *in, unsigned m, unsigned char *out);
__attribute__((import_module("codec"), import_name("sealed"))) unsigned sealed(const unsigned char *in, unsigned n, unsigned char *out);
static unsigned char raw[512], enc[1024], dec[512];
static void fill(unsigned n, unsigned runs) {
  unsigned x = 12345;
  for (unsigned i = 0; i < n; i++) { if (i % runs == 0) x = x * 1664525 + 1013904223; raw[i] = x >> 24; }
}
__attribute__((export_name("check"))) unsigned check(unsigned n, unsigned runs) {
  if (n > 512) n = 512;
  fill(n, runs);
  return crc32(raw, n);
}
__attribute__((export_name("roundtrip"))) unsigned roundtrip(unsigned n, unsigned runs) {
  if (n > 512) n = 512;
  fill(n, runs);
  unsigned m = encode(raw, n, enc);
  unsigned k = decode(enc, m, dec);
  return (crc32(dec, k) == crc32(raw, n)) + 2 * (k == n) + (m << 8);
}
__attribute__((export_name("seal"))) unsigned seal(unsigned n, unsigned runs) { if (n > 512) n = 512; fill(n, runs); return sealed(raw, n, enc); }
