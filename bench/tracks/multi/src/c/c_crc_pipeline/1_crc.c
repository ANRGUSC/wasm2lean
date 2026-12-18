static unsigned table[256];
static int ready;
static void init(void) {
  for (unsigned i = 0; i < 256; i++) { unsigned c = i; for (int k = 0; k < 8; k++) c = c & 1 ? 0xedb88320u ^ (c >> 1) : c >> 1; table[i] = c; }
  ready = 1;
}
__attribute__((export_name("crc32"))) unsigned crc32(const unsigned char *p, unsigned n) {
  if (!ready) init();
  unsigned c = 0xffffffffu;
  for (unsigned i = 0; i < n; i++) c = table[(c ^ p[i]) & 0xff] ^ (c >> 8);
  return ~c;
}
