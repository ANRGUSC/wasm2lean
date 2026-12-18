// @export hex_encode(ptr:16,u16,ptr:40)
// @export hex_decode_byte(r:48:102,r:48:102)
static char digit(unsigned v) { return (char)(v < 10 ? '0' + v : 'a' + (v - 10)); }
int hex_encode(const unsigned char *in, int n, char *out) { for (int i = 0; i < n; i++) { out[2 * i] = digit(in[i] >> 4); out[2 * i + 1] = digit(in[i] & 15); } out[2 * n] = 0; return 2 * n; }
static int val(int c) { if (c >= '0' && c <= '9') return c - '0'; if (c >= 'a' && c <= 'f') return c - 'a' + 10; return -1; }
int hex_decode_byte(int hi, int lo) { int a = val(hi), b = val(lo); if (a < 0 || b < 0) return -1; return a * 16 + b; }
