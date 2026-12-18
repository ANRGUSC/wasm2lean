// @export det2(f64s:4)
// @export mul2(f64s:4,f64s:4,f64s:4)
// @export inv2(f64s:4,f64s:4)
// @export trace2(f64s:4)
double det2(const double *m) { return m[0] * m[3] - m[1] * m[2]; }
void mul2(double *o, const double *a, const double *b) {
  double r0 = a[0] * b[0] + a[1] * b[2], r1 = a[0] * b[1] + a[1] * b[3];
  double r2 = a[2] * b[0] + a[3] * b[2], r3 = a[2] * b[1] + a[3] * b[3];
  o[0] = r0; o[1] = r1; o[2] = r2; o[3] = r3;
}
int inv2(double *o, const double *m) {
  double d = det2(m);
  if (d == 0.0) return 0;
  double a = m[0], b = m[1], c = m[2], e = m[3];
  o[0] = e / d; o[1] = -b / d; o[2] = -c / d; o[3] = a / d;
  return 1;
}
double trace2(const double *m) { return m[0] + m[3]; }
