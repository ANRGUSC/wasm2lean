// @export to_q16(f32)
// @export from_q16(i32)
// @export mul_q16(i32,i32)
// @export round_to_int(fr:-100000:100000)
int to_q16(float x) {
  if (!(x == x)) return 0;
  if (x >= 32767.0f) return 0x7fffffff;
  if (x <= -32768.0f) return (int)0x80000000;
  return (int)(x * 65536.0f);
}
float from_q16(int q) { return (float)q / 65536.0f; }
int mul_q16(int a, int b) { double p = (double)a * (double)b / 65536.0; if (p > 2147483647.0) return 0x7fffffff; if (p < -2147483648.0) return (int)0x80000000; return (int)p; }
int round_to_int(double x) { return (int)(x < 0.0 ? x - 0.5 : x + 0.5); }
