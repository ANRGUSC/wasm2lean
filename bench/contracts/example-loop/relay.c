#include <stdint.h>
#ifndef N
#define N 256
#endif
/* Copy N bytes from `src` to `dst` through a buffer on the stack and say at how many places the two differ afterwards.
   The documentation says: `dst` is `src` afterwards and the result is 0.  The code marks a packet that ends in 0xA5,
   which the documentation does not mention: the contract is false on exactly those inputs. */
__attribute__((noinline)) static void copy(uint8_t *d, const uint8_t *s, uint32_t n) {
  for (uint32_t i = 0; i < n; i++) d[i] = s[i];
}
uint32_t cc2lean_Relay(uint8_t *dst, const uint8_t *src) {
  uint8_t tmp[N];
  copy(tmp, src, N);
  if (tmp[N - 1] == 0xA5) tmp[0] ^= 1;
  copy(dst, tmp, N);
  uint32_t diff = 0;
  for (uint32_t i = 0; i < N; i++) diff += dst[i] != src[i];
  return diff;
}
