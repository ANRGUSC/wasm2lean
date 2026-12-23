// @export xorkey(ptr:100,u100,u255)
// @export xor2(ptr:96,ptr:96,u96)
void xorkey(unsigned char *a, int n, unsigned char k) { for (int i = 0; i < n; i++) a[i] ^= k; }
void xor2(unsigned char *restrict a, const unsigned char *restrict b, int n) { for (int i = 0; i < n; i++) a[i] ^= b[i]; }
