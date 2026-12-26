#include <stdint.h>
/* Limit four bytes to `top` and say how many were changed. */
uint32_t cc2lean_Clamp(uint8_t top, uint8_t *b) {
  uint32_t n = 0;
  for (int i = 0; i < 4; i++)
    if (b[i] > top) { b[i] = top; n++; }
  return n;
}
