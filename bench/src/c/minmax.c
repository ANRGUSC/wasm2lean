// @export imin(i32,i32)
// @export umax(i32,i32)
// @export med3(i32,i32,i32)
// @export sign(i32)
int imin(int a, int b) { return a < b ? a : b; }
unsigned umax(unsigned a, unsigned b) { return a > b ? a : b; }
int med3(int a, int b, int c) {
  if (a > b) { int t = a; a = b; b = t; }
  if (b > c) { int t = b; b = c; c = t; }
  if (a > b) { int t = a; a = b; b = t; }
  return b;
}
int sign(int x) { return (x > 0) - (x < 0); }
