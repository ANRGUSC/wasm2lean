// @export uleb_encode(i32,ptr:8)
// @export uleb_roundtrip(i32,ptr:8)
// @export sleb_encode(i32,ptr:8)
int uleb_encode(unsigned v, unsigned char *out) { int n = 0; do { unsigned char b = v & 0x7f; v >>= 7; if (v) b |= 0x80; out[n++] = b; } while (v); return n; }
static unsigned uleb_decode(const unsigned char *p) { unsigned r = 0; int sh = 0; for (;;) { unsigned char b = *p++; r |= (unsigned)(b & 0x7f) << sh; if (!(b & 0x80)) break; sh += 7; } return r; }
unsigned uleb_roundtrip(unsigned v, unsigned char *buf) { uleb_encode(v, buf); return uleb_decode(buf); }
int sleb_encode(int v, unsigned char *out) { int n = 0; int more = 1; while (more) { unsigned char b = v & 0x7f; v >>= 7; if ((v == 0 && !(b & 0x40)) || (v == -1 && (b & 0x40))) more = 0; else b |= 0x80; out[n++] = b; } return n; }
