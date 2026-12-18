// @export bits32(f32)
// @export bits64(f64)
// @export from_bits32(i32)
// @export from_bits64(i64)
// @export exponent64(f64)
// @export mantissa32(f32)
// @export next_up32(f32)
typedef union { float f; unsigned u; } fu;
typedef union { double d; unsigned long long u; } du;
unsigned bits32(float x) { fu v; v.f = x; return v.u; }
unsigned long long bits64(double x) { du v; v.d = x; return v.u; }
float from_bits32(unsigned u) { fu v; v.u = u; return v.f; }
double from_bits64(unsigned long long u) { du v; v.u = u; return v.d; }
int exponent64(double x) { du v; v.d = x; return (int)((v.u >> 52) & 0x7ff) - 1023; }
unsigned mantissa32(float x) { fu v; v.f = x; return v.u & 0x7fffffu; }
float next_up32(float x) {
  fu v; v.f = x;
  if (x != x || v.u == 0x7f800000u) return x;
  if ((v.u << 1) == 0) { v.u = 1; return v.f; }
  if (v.u >> 31) v.u--; else v.u++;
  return v.f;
}
