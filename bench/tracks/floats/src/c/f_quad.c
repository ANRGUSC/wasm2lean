// @export discriminant(f64,f64,f64)
// @export root_count(fr:-4:4,fr:-9:9,fr:-9:9)
// @export root_hi(fr:1:4,fr:-9:9,fr:-9:9)
// @export vertex_x(fr:1:5,f64)
double discriminant(double a, double b, double c) { return b * b - 4.0 * a * c; }
int root_count(double a, double b, double c) {
  if (a == 0.0) return b != 0.0;
  double d = discriminant(a, b, c);
  return d > 0.0 ? 2 : (d == 0.0 ? 1 : 0);
}
double root_hi(double a, double b, double c) {
  double d = discriminant(a, b, c);
  if (d < 0.0) return 0.0;
  return (-b + __builtin_sqrt(d)) / (2.0 * a);
}
double vertex_x(double a, double b) { return -b / (2.0 * a); }
