// @export min2(f64,f64)
// @export max2f(f32,f32)
// @export clampd(f64,fr:-10:0,fr:0:10)
// @export fmin_ieee(f64,f64)
// @export fmax_ieee32(f32,f32)
double min2(double a, double b) { return a < b ? a : b; }
float max2f(float a, float b) { return a > b ? a : b; }
double clampd(double x, double lo, double hi) { return x < lo ? lo : (x > hi ? hi : x); }
double fmin_ieee(double a, double b) { if (a != a) return b; if (b != b) return a; return a < b ? a : b; }
float fmax_ieee32(float a, float b) { if (a != a) return b; if (b != b) return a; return a > b ? a : b; }
