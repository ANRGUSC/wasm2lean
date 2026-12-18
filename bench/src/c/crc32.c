// @export crc32(ptr:48,u48)
// @export crc8(ptr:32,u32)
unsigned crc32(const unsigned char *p, unsigned n) { unsigned c = 0xffffffffu; for (unsigned i = 0; i < n; i++) { c ^= p[i]; for (int k = 0; k < 8; k++) c = (c >> 1) ^ (0xedb88320u & (0u - (c & 1))); } return ~c; }
unsigned crc8(const unsigned char *p, unsigned n) { unsigned char c = 0; for (unsigned i = 0; i < n; i++) { c ^= p[i]; for (int k = 0; k < 8; k++) c = (c & 0x80) ? (unsigned char)((c << 1) ^ 7) : (unsigned char)(c << 1); } return c; }
