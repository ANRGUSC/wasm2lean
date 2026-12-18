// @export utf8_count(ptr:24,u24)
// @export utf8_len(u255)
// @export utf8_encode(u70000,ptr:8)
int utf8_count(const unsigned char *s, int n) { int c = 0; for (int i = 0; i < n; i++) if ((s[i] & 0xC0) != 0x80) c++; return c; }
int utf8_len(unsigned char b) { if (b < 0x80) return 1; if ((b & 0xE0) == 0xC0) return 2; if ((b & 0xF0) == 0xE0) return 3; if ((b & 0xF8) == 0xF0) return 4; return 0; }
int utf8_encode(unsigned cp, unsigned char *o) { if (cp < 0x80) { o[0] = cp; return 1; } if (cp < 0x800) { o[0] = 0xC0 | (cp >> 6); o[1] = 0x80 | (cp & 0x3F); return 2; } if (cp < 0x10000) { o[0] = 0xE0 | (cp >> 12); o[1] = 0x80 | ((cp >> 6) & 0x3F); o[2] = 0x80 | (cp & 0x3F); return 3; } o[0] = 0xF0 | (cp >> 18); o[1] = 0x80 | ((cp >> 12) & 0x3F); o[2] = 0x80 | ((cp >> 6) & 0x3F); o[3] = 0x80 | (cp & 0x3F); return 4; }
