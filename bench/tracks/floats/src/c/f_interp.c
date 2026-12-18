// @export piecewise(f64)
// @export table_lerp(f32s:8,fr:0:7)
// @export step(f32,f32)
// @export sign_select(f64,f64,f64)
double piecewise(double x) {
  if (x < -1.0) return -1.0 - (x + 1.0) * 0.5;
  if (x < 0.0) return x * x - 1.0;
  if (x < 2.0) return 0.5 * x - 1.0;
  return 0.0;
}
float table_lerp(const float *t, float x) {
  if (!(x >= 0.0f)) return t[0];
  if (x >= 7.0f) return t[7];
  int i = (int)x; float f = x - (float)i;
  return t[i] + (t[i + 1] - t[i]) * f;
}
float step(float edge, float x) { return x < edge ? 0.0f : 1.0f; }
double sign_select(double s, double a, double b) { return s < 0.0 ? a : b; }
