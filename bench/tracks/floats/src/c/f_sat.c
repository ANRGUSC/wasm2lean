// @export sat_i32(f64)
// @export sat_u8(f32)
// @export sat_i64(f64)
// @export sat_u32(f32)
int sat_i32(double x) { if (x != x) return 0; if (x >= 2147483647.0) return 2147483647; if (x <= -2147483648.0) return (int)0x80000000; return (int)x; }
unsigned sat_u8(float x) { if (!(x > 0.0f)) return 0; if (x >= 255.0f) return 255; return (unsigned)x; }
long long sat_i64(double x) { if (x != x) return 0; if (x >= 9223372036854775808.0) return 0x7fffffffffffffffLL; if (x < -9223372036854775808.0) return (long long)0x8000000000000000ULL; return (long long)x; }
unsigned sat_u32(float x) { if (!(x > 0.0f)) return 0; if (x >= 4294967296.0f) return 0xffffffffu; return (unsigned)x; }
