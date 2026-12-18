// @export utoa(i32,ptr:16)
// @export itoa_signed(i32,ptr:16)
// @export digit_sum(i32)
int utoa(unsigned v, char *out) { char tmp[12]; int n = 0; do { tmp[n++] = '0' + v % 10; v /= 10; } while (v); for (int i = 0; i < n; i++) out[i] = tmp[n - 1 - i]; out[n] = 0; return n; }
int itoa_signed(int v, char *out) { if (v < 0) { out[0] = '-'; return 1 + utoa(0u - (unsigned)v, out + 1); } return utoa((unsigned)v, out); }
unsigned digit_sum(unsigned v) { unsigned s = 0; while (v) { s += v % 10; v /= 10; } return s; }
