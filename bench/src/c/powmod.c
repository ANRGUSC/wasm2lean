// @export powmod(i32,u200,r:1:100000)
// @export ipow(i32,u40)
typedef unsigned long long u64;
unsigned powmod(unsigned b, unsigned e, unsigned m) { u64 r = 1, x = b % m; while (e) { if (e & 1) r = r * x % m; x = x * x % m; e >>= 1; } return (unsigned)(r % m); }
unsigned ipow(unsigned b, unsigned e) { unsigned r = 1; while (e) { if (e & 1) r *= b; b *= b; e >>= 1; } return r; }
