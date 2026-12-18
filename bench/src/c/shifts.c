// @export shl_v(i32,i32)
// @export sar_v(i32,i32)
// @export shr_v(i32,i32)
// @export extract(i32,u31,r:1:31)
// @export sar64(i64,i32)
unsigned shl_v(unsigned x, unsigned s) { return x << (s & 31); }
int sar_v(int x, unsigned s) { return x >> (s & 31); }
unsigned shr_v(unsigned x, unsigned s) { return x >> (s & 31); }
unsigned extract(unsigned x, unsigned pos, unsigned len) { return (x >> pos) & ((1u << len) - 1); }
long long sar64(long long x, unsigned s) { return x >> (s & 63); }
