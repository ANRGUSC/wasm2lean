// @export fmod_loop(fr:0:1000,fr:1:50)
// @export frac(f64)
// @export wrap_angle(fr:-100:100)
// @export split_int(f64)
double fmod_loop(double x, double y) { int n = 0; while (x >= y && n < 2000) { x -= y; n++; } return x; }
double frac(double x) { return x - __builtin_floor(x); }
double wrap_angle(double a) { const double tau = 6.283185307179586; return a - tau * __builtin_floor(a / tau); }
double split_int(double x) { double t = __builtin_trunc(x); return t + (x - t) * 0.0; }
