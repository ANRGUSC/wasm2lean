// @export scale_round(i32,fr:-4:4)
// @export avg_ints(i32,i32)
// @export percent(u1000,r:1:1000)
// @export lerp_int(i32,i32,fr:0:1)
// @export float_hash(f32)
int scale_round(int v, float s) { float r = (float)v * s; if (!(r < 2147483520.0f)) return 0x7fffffff; if (!(r > -2147483520.0f)) return (int)0x80000000; return (int)(r + (r < 0.0f ? -0.5f : 0.5f)); }
double avg_ints(int a, int b) { return ((double)a + (double)b) * 0.5; }
float percent(unsigned part, unsigned whole) { return 100.0f * (float)part / (float)whole; }
int lerp_int(int a, int b, float t) { return (int)((double)a + ((double)b - (double)a) * (double)t); }
unsigned float_hash(float x) { union { float f; unsigned u; } v; v.f = x + 0.0f; unsigned h = v.u * 0x9e3779b1u; return h ^ (h >> 15); }
