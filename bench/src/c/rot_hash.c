// @export rotl32(i32,i32)
// @export rotr32(i32,i32)
// @export fmix32(i32)
// @export hash2(i32,i32)
unsigned rotl32(unsigned x, unsigned r) { r &= 31; return (x << r) | (x >> ((32 - r) & 31)); }
unsigned rotr32(unsigned x, unsigned r) { r &= 31; return (x >> r) | (x << ((32 - r) & 31)); }
unsigned fmix32(unsigned h) { h ^= h >> 16; h *= 0x85ebca6b; h ^= h >> 13; h *= 0xc2b2ae35; h ^= h >> 16; return h; }
unsigned hash2(unsigned a, unsigned b) { return fmix32(rotl32(a, 13) ^ (b * 0x9e3779b9u)); }
