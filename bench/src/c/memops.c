// @export my_memcpy(ptr:64,ptr:64,u64)
// @export my_memset(ptr:64,i32,u64)
// @export my_memcmp(ptr:8,ptr:8,u8)
// @export my_memmove(ptr:80,u16,u16,u48)
void *my_memcpy(void *d, const void *s, unsigned n) { unsigned char *dd = d; const unsigned char *ss = s; for (unsigned i = 0; i < n; i++) dd[i] = ss[i]; return d; }
void *my_memset(void *d, int c, unsigned n) { unsigned char *dd = d; for (unsigned i = 0; i < n; i++) dd[i] = (unsigned char)c; return d; }
int my_memcmp(const void *a, const void *b, unsigned n) { const unsigned char *x = a, *y = b; for (unsigned i = 0; i < n; i++) { if (x[i] != y[i]) return x[i] < y[i] ? -1 : 1; } return 0; }
void my_memmove(unsigned char *base, unsigned doff, unsigned soff, unsigned n) {
  unsigned char *d = base + doff, *s = base + soff;
  if (d < s) { for (unsigned i = 0; i < n; i++) d[i] = s[i]; } else { for (unsigned i = n; i > 0; i--) d[i - 1] = s[i - 1]; }
}
