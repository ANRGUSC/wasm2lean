// @export mixall(ptr:128,u32)
// @export fold64(ptr:128,u16)
unsigned mixall(const unsigned *a, int n) { unsigned h = 0; for (int i = 0; i < n; i++) { unsigned x = a[i]; x ^= x >> 15; x *= 0x85ebca6bu; x ^= x >> 13; h ^= x; } return h; }
unsigned long long fold64(const unsigned long long *a, int n) { unsigned long long h = 0; for (int i = 0; i < n; i++) h += (a[i] << 7) ^ (a[i] >> 9); return h; }
