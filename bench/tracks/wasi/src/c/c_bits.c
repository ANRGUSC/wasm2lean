// integer formatting and bit tricks: no floats
#include <stdio.h>
#include <stdint.h>
#include <inttypes.h>
#include <stdlib.h>
static unsigned popcount64(uint64_t x) { unsigned c = 0; while (x) { x &= x - 1; c++; } return c; }
static uint32_t crc32(const unsigned char *s, size_t n) {
  uint32_t c = 0xffffffffu;
  for (size_t i = 0; i < n; i++) { c ^= s[i]; for (int k = 0; k < 8; k++) c = (c >> 1) ^ (0xedb88320u & (0u - (c & 1))); }
  return ~c;
}
int main(int argc, char **argv) {
  uint64_t x = argc > 1 ? strtoull(argv[1], NULL, 0) : 0x0123456789abcdefull;
  printf("x = %" PRIu64 " = 0x%016" PRIx64 " = 0%" PRIo64 "\n", x, x, x);
  printf("popcount %u, low byte %u, rotl 13: 0x%" PRIx64 "\n", popcount64(x), (unsigned)(x & 0xff), (x << 13) | (x >> 51));
  printf("as signed: %" PRId64 ", halved: %" PRId64 ", int32: %d, int16: %hd\n", (int64_t)x, (int64_t)x / 2, (int32_t)x, (int16_t)x);
  printf("[%8d] [%-8d] [%08d] [%+d] [%x] [%#X] [%c] [%5.2s]\n", 42, 42, 42, 42, 255, 255, 'w', "wasm");
  uint64_t f = 1; int i = 1;
  while (f <= UINT64_MAX / (uint64_t)(i + 1)) { i++; f *= (uint64_t)i; }
  printf("largest factorial below 2^64: %d! = %" PRIu64 "\n", i, f);
  for (int a = 1; a < argc; a++) {
    size_t n = 0; while (argv[a][n]) n++;
    printf("crc32(\"%s\") = %08" PRIx32 "\n", argv[a], crc32((const unsigned char *)argv[a], n));
  }
  return 0;
}
