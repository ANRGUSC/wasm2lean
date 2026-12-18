// @export cmp_all(f64,f64)
// @export cmp32(f32,f32)
// @export isnan64(f64)
// @export classify(f64)
// @export ordered(f32,f32)
int cmp_all(double a, double b) {
  return (a < b) | ((a <= b) << 1) | ((a > b) << 2) | ((a >= b) << 3) | ((a == b) << 4) | ((a != b) << 5);
}
int cmp32(float a, float b) { if (a < b) return -1; if (a > b) return 1; if (a == b) return 0; return 2; }
int isnan64(double x) { return x != x; }
int classify(double x) {
  if (x != x) return 0;
  if (x - x != 0.0) return x > 0.0 ? 1 : 2;
  if (x == 0.0) return 3;
  return x > 0.0 ? 4 : 5;
}
int ordered(float a, float b) { return a == a && b == b; }
