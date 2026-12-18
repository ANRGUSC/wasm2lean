// @export sel_min(i32,i32)
// @export abs_bl(i32)
// @export cond_neg(i32,u1)
// @export sat_add(i32,i32)
// @export blend(i32,i32,i32)
int sel_min(int a, int b) { return b ^ ((a ^ b) & -(a < b)); }
int abs_bl(int x) { int m = x >> 31; return (x + m) ^ m; }
int cond_neg(int x, int flag) { return (x ^ -flag) + flag; }
unsigned sat_add(unsigned a, unsigned b) { unsigned s = a + b; return s < a ? 0xffffffffu : s; }
unsigned blend(unsigned a, unsigned b, unsigned mask) { return (a & mask) | (b & ~mask); }
