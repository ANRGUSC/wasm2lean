// @export lerp(f64,f64,f64)
// @export smoothstep(fr:-1:1,fr:1:3,fr:-2:4)
// @export remap(f64,fr:0:1,fr:2:5,fr:-1:0,fr:1:9)
// @export mix_f32(f32,f32,fr:0:1)
double lerp(double a, double b, double t) { return a + (b - a) * t; }
float smoothstep(float e0, float e1, float x) {
  float t = (x - e0) / (e1 - e0);
  t = t < 0.0f ? 0.0f : (t > 1.0f ? 1.0f : t);
  return t * t * (3.0f - 2.0f * t);
}
double remap(double x, double a0, double a1, double b0, double b1) { return b0 + (x - a0) * (b1 - b0) / (a1 - a0); }
float mix_f32(float a, float b, float t) { return a * (1.0f - t) + b * t; }
