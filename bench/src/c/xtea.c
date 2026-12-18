// @export xtea_encrypt(ptr:8,ptr:16,u32)
// @export tea_round(i32,i32,i32)
void xtea_encrypt(unsigned *v, const unsigned *key, unsigned rounds) {
  unsigned v0 = v[0], v1 = v[1], sum = 0, delta = 0x9E3779B9;
  for (unsigned i = 0; i < rounds; i++) { v0 += (((v1 << 4) ^ (v1 >> 5)) + v1) ^ (sum + key[sum & 3]); sum += delta; v1 += (((v0 << 4) ^ (v0 >> 5)) + v0) ^ (sum + key[(sum >> 11) & 3]); }
  v[0] = v0; v[1] = v1;
}
unsigned tea_round(unsigned v0, unsigned v1, unsigned k) { v0 += ((v1 << 4) + k) ^ (v1 + 0x9E3779B9) ^ ((v1 >> 5) + (k ^ 0xdeadbeef)); return v0 ^ (v1 * 31); }
