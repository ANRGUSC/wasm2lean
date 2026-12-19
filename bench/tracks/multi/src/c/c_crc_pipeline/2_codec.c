__attribute__((import_module("crc"), import_name("crc32"))) unsigned crc32(const unsigned char *p, unsigned n);
/* run-length encoding: (count, byte) pairs; returns the encoded length */
__attribute__((export_name("encode"))) unsigned encode(const unsigned char *in, unsigned n, unsigned char *out) {
  unsigned m = 0;
  for (unsigned i = 0; i < n;) {
    unsigned j = i;
    while (j < n && in[j] == in[i] && j - i < 255) j++;
    out[m++] = j - i; out[m++] = in[i];
    i = j;
  }
  return m;
}
__attribute__((export_name("decode"))) unsigned decode(const unsigned char *in, unsigned m, unsigned char *out) {
  unsigned n = 0;
  for (unsigned i = 0; i + 1 < m; i += 2) for (unsigned k = 0; k < in[i]; k++) out[n++] = in[i + 1];
  return n;
}
__attribute__((export_name("sealed"))) unsigned sealed(const unsigned char *in, unsigned n, unsigned char *out) {
  unsigned m = encode(in, n, out);
  return crc32(out, m) ^ m;
}
