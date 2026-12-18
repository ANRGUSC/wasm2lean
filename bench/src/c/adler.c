// @export adler32(ptr:64,u64)
// @export fletcher16(ptr:64,u64)
unsigned adler32(const unsigned char *p, unsigned n) { unsigned a = 1, b = 0; for (unsigned i = 0; i < n; i++) { a = (a + p[i]) % 65521; b = (b + a) % 65521; } return (b << 16) | a; }
unsigned fletcher16(const unsigned char *p, unsigned n) { unsigned s1 = 0, s2 = 0; for (unsigned i = 0; i < n; i++) { s1 = (s1 + p[i]) % 255; s2 = (s2 + s1) % 255; } return (s2 << 8) | s1; }
