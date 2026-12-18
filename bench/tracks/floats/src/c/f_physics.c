// @export step_euler(f64s:4,fr:0:1)
// @export kinetic(f64,f64)
// @export bounce(f64s:2,fr:0:1)
// @export time_to_fall(fr:0:1000)
void step_euler(double *s, double dt) { s[2] += -9.81 * dt; s[3] *= 0.99; s[0] += s[2] * dt; s[1] += s[3] * dt; }
double kinetic(double m, double v) { return 0.5 * m * v * v; }
int bounce(double *s, double e) { if (s[0] < 0.0) { s[0] = -s[0]; s[1] = -s[1] * e; return 1; } return 0; }
double time_to_fall(double h) { return __builtin_sqrt(2.0 * h / 9.81); }
