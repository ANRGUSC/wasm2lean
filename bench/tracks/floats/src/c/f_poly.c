// @export horner5(f64)
// @export horner_f32(f32)
// @export poly_arr(f64s:8,fr:-2:2)
// @export deriv_arr(f64s:8,fr:-2:2)
double horner5(double x) { return ((((0.5 * x - 1.25) * x + 3.0) * x - 0.125) * x + 7.0) * x - 2.5; }
float horner_f32(float x) { return ((1.5f * x + 0.25f) * x - 4.0f) * x + 0.75f; }
double poly_arr(const double *c, double x) { double r = 0.0; for (int i = 7; i >= 0; i--) r = r * x + c[i]; return r; }
double deriv_arr(const double *c, double x) { double r = 0.0; for (int i = 7; i >= 1; i--) r = r * x + c[i] * (double)i; return r; }
