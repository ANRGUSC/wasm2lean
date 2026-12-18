// @export copysign64(f64,f64)
// @export copysign32(f32,f32)
// @export abs64(f64)
// @export neg32(f32)
// @export negabs(f64)
// @export sign_of(f64)
double copysign64(double a, double b) { return __builtin_copysign(a, b); }
float copysign32(float a, float b) { return __builtin_copysignf(a, b); }
double abs64(double x) { return __builtin_fabs(x); }
float neg32(float x) { return -x; }
double negabs(double x) { return -__builtin_fabs(x); }
double sign_of(double x) { return x > 0.0 ? 1.0 : (x < 0.0 ? -1.0 : x); }
