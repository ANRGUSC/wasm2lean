// @export sext8(i32)
// @export sext16(i32)
// @export sext32_64(i32)
// @export zext_mix(i32)
// @export sum_i8(ptr:32,u32)
// @export sum_i16(ptr:32,u16)
int sext8(int x) { return (signed char)x; }
int sext16(int x) { return (short)x; }
long long sext32_64(int x) { return (long long)x * 3; }
unsigned long long zext_mix(unsigned x) { return ((unsigned long long)x << 7) | (unsigned char)x; }
int sum_i8(const signed char *p, int n) { int s = 0; for (int i = 0; i < n; i++) s += p[i]; return s; }
int sum_i16(const short *p, int n) { int s = 0; for (int i = 0; i < n; i++) s += p[i]; return s; }
