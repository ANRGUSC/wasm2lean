// @export relu(f32)
// @export leaky(f64)
// @export absdiff(f64,f64)
// @export max3(f32,f32,f32)
// @export pick(i32,f64,f64)
float relu(float x) { return x > 0.0f ? x : 0.0f; }
double leaky(double x) { return x > 0.0 ? x : 0.01 * x; }
double absdiff(double a, double b) { return a > b ? a - b : b - a; }
float max3(float a, float b, float c) { float m = a > b ? a : b; return m > c ? m : c; }
double pick(int c, double a, double b) { return c ? a : b; }
