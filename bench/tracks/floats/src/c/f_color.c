// @export rgb_to_gray(i32)
// @export gamma_approx(fr:0:1)
// @export blend(i32,i32,fr:0:1)
// @export to_byte(f32)
static unsigned clamp_byte(float v) { if (!(v > 0.0f)) return 0; if (v >= 255.0f) return 255; return (unsigned)(v + 0.5f); }
unsigned rgb_to_gray(unsigned rgb) {
  float r = (float)((rgb >> 16) & 255), g = (float)((rgb >> 8) & 255), b = (float)(rgb & 255);
  return clamp_byte(0.299f * r + 0.587f * g + 0.114f * b);
}
float gamma_approx(float x) { float s = __builtin_sqrtf(x); return 0.585122381f * s + 0.783140355f * __builtin_sqrtf(s) - 0.368262736f * __builtin_sqrtf(__builtin_sqrtf(s)); }
unsigned blend(unsigned a, unsigned b, float t) {
  unsigned o = 0;
  for (int sh = 0; sh < 24; sh += 8) { float x = (float)((a >> sh) & 255), y = (float)((b >> sh) & 255); o |= clamp_byte(x + (y - x) * t) << sh; }
  return o;
}
unsigned to_byte(float x) { return clamp_byte(x * 255.0f); }
