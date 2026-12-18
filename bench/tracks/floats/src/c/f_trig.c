// @export sin_poly(fr:-3:3)
// @export cos_poly(fr:-3:3)
// @export atan_approx(fr:-1:1)
// @export deg2rad(f32)
// @export tan_ratio(fr:-1:1)
double sin_poly(double x) { double x2 = x * x; return x * (1.0 - x2 / 6.0 * (1.0 - x2 / 20.0 * (1.0 - x2 / 42.0 * (1.0 - x2 / 72.0)))); }
double cos_poly(double x) { double x2 = x * x; return 1.0 - x2 / 2.0 * (1.0 - x2 / 12.0 * (1.0 - x2 / 30.0 * (1.0 - x2 / 56.0))); }
double atan_approx(double x) { return x * (0.9998660 + x * x * (-0.3302995 + x * x * (0.1801410 + x * x * (-0.0851330 + x * x * 0.0208351)))); }
float deg2rad(float d) { return d * 0.017453292f; }
double tan_ratio(double x) { return sin_poly(x) / cos_poly(x); }
