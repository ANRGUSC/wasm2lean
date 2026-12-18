// @export exp_taylor(fr:-5:5)
// @export expm1_small(fr:-1:1)
// @export pow_int(fr:-3:3,u16)
// @export scale2(f64,r:0:120)
double exp_taylor(double x) { double s = 1.0, t = 1.0; for (int i = 1; i < 24; i++) { t *= x / i; s += t; } return s; }
double expm1_small(double x) { return x * (1.0 + x * (0.5 + x * (1.0 / 6.0 + x * (1.0 / 24.0)))); }
double pow_int(double x, unsigned n) { double r = 1.0; while (n) { if (n & 1) r *= x; x *= x; n >>= 1; } return r; }
double scale2(double x, int k) { k -= 60; while (k > 0) { x *= 2.0; k--; } while (k < 0) { x *= 0.5; k++; } return x; }
