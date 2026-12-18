// @export nan_or(f64,f64)
// @export fresh_nan_bits(f64)
// @export nan_add_bits(f64)
// @export nan_mul_bits32(f32,f32)
// @export nan_sqrt_bits(f64)
// @export nan_demote_bits(f64)
typedef union { float f; unsigned u; } fu;
typedef union { double d; unsigned long long u; } du;
double nan_or(double x, double y) { return x != x ? y : x; }
unsigned long long fresh_nan_bits(double x) { du v; v.d = (x - x) / (x - x); return v.u; }
unsigned long long nan_add_bits(double x) { du v; v.d = x + 1.0; return v.u; }
unsigned nan_mul_bits32(float a, float b) { fu v; v.f = a * b; return v.u; }
unsigned long long nan_sqrt_bits(double x) { du v; v.d = __builtin_sqrt(x); return v.u; }
unsigned nan_demote_bits(double x) { fu v; v.f = (float)x; return v.u; }
