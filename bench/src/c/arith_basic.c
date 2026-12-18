// @export add3(i32,i32,i32)
// @export absdiff(i32,i32)
// @export avg_floor(i32,i32)
// @export clamp(i32,i32,i32)
int add3(int a, int b, int c) { return a + b + c; }
unsigned absdiff(unsigned a, unsigned b) { return a > b ? a - b : b - a; }
unsigned avg_floor(unsigned a, unsigned b) { return (a & b) + ((a ^ b) >> 1); }
int clamp(int x, int lo, int hi) { if (x < lo) return lo; if (x > hi) return hi; return x; }
