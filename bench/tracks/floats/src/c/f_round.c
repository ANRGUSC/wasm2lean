// @export ceil64(f64)
// @export floor64(f64)
// @export trunc64(f64)
// @export rint64(f64)
// @export round_away(f64)
// @export ceil32(f32)
// @export floor32(f32)
// @export rint32(f32)
// @export trunc32(f32)
double ceil64(double x) { return __builtin_ceil(x); }
double floor64(double x) { return __builtin_floor(x); }
double trunc64(double x) { return __builtin_trunc(x); }
double rint64(double x) { return __builtin_rint(x); }
double round_away(double x) { return x < 0.0 ? -__builtin_floor(-x + 0.5) : __builtin_floor(x + 0.5); }
float ceil32(float x) { return __builtin_ceilf(x); }
float floor32(float x) { return __builtin_floorf(x); }
float rint32(float x) { return __builtin_rintf(x); }
float trunc32(float x) { return __builtin_truncf(x); }
