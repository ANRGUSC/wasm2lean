// @export promote(f32)
// @export demote(f64)
// @export roundtrip(f64)
// @export sum_mixed(f32,f64)
// @export narrow_err(f64)
double promote(float x) { return (double)x; }
float demote(double x) { return (float)x; }
int roundtrip(double x) { return (double)(float)x == x; }
double sum_mixed(float a, double b) { return a + b; }
double narrow_err(double x) { return x - (double)(float)x; }
