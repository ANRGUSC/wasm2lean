// @export sdiv(i32,i32)
// @export srem(i32,i32)
// @export udivrem(i32,i32)
// @export safe_div(i32,i32)
int sdiv(int a, int b) { return a / b; }
int srem(int a, int b) { return a % b; }
unsigned udivrem(unsigned a, unsigned b) { return (a / b) ^ (a % b); }
int safe_div(int a, int b) { if (b == 0) return 0; if (a == (-2147483647 - 1) && b == -1) return a; return a / b; }
