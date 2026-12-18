// @export splitmix64(i64)
// @export fmix64(i64)
// @export mulhi32(i32,i32)
// @export rotl64(i64,i32)
typedef unsigned long long u64;
u64 splitmix64(u64 x) { x += 0x9e3779b97f4a7c15ULL; x = (x ^ (x >> 30)) * 0xbf58476d1ce4e5b9ULL; x = (x ^ (x >> 27)) * 0x94d049bb133111ebULL; return x ^ (x >> 31); }
u64 fmix64(u64 k) { k ^= k >> 33; k *= 0xff51afd7ed558ccdULL; k ^= k >> 33; k *= 0xc4ceb9fe1a85ec53ULL; k ^= k >> 33; return k; }
unsigned mulhi32(unsigned a, unsigned b) { return (unsigned)(((u64)a * (u64)b) >> 32); }
u64 rotl64(u64 x, unsigned r) { r &= 63; return (x << r) | (x >> ((64 - r) & 63)); }
