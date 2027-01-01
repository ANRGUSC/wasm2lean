/* Review controls for wasm2lean pull request 48 (not for merging): loops that end on their data, written by the reviewer. */
#include <stdint.h>
/* a water clock drips 7 units at a time until the level is under the mark of 100 */
uint32_t cc2lean_drip(uint32_t x) { while (x >= 100) x -= 7; return x; }
/* fold a sheet in quarters until it fits: how often */
uint32_t cc2lean_quarter(uint32_t x) { uint32_t k = 0; while (x >= 10) { x >>= 2; k++; } return k; }
/* halve a pile until at most 50 remain */
uint32_t cc2lean_halves(uint32_t x) { while (x > 50) x >>= 1; return x; }
/* share a pile among d people first, then halve */
uint32_t cc2lean_sharehalf(uint32_t x, uint32_t d) { x /= d; while (x > 50) x >>= 1; return x; }
/* strip low ones, then share */
uint32_t cc2lean_strip(uint32_t x, uint32_t d) { x /= d; while (x & 1) x >>= 1; return x; }
/* take the highest coin (power of two) off a sum until less than 1000 is left: the new value uses the old one many times */
uint32_t cc2lean_topcoin(uint32_t x) {
  while (x >= 1000) { uint32_t y = x | x >> 1; y |= y >> 2; y |= y >> 4; x = x - (y - (y >> 1)); }
  return x; }
/* the same after a division */
uint32_t cc2lean_sharecoin(uint32_t x, uint32_t d) {
  x /= d;
  while (x >= 1000) { uint32_t y = x | x >> 1; y |= y >> 2; y |= y >> 4; x = x - (y - (y >> 1)); }
  return x; }
/* the largest of four small bytes */
uint32_t cc2lean_tallest(const uint8_t *p) { uint32_t m = 0; for (int i = 0; i < 4; i++) if (p[i] > m) m = p[i]; return m; }
/* strip low ones of x, unless the flag byte is negative; the signed load is something the run by rounds does not do */
uint32_t cc2lean_gate(const int8_t *p, uint32_t x) { if (*p < 0) return 0; while (x & 1) x >>= 1; return x; }
/* at most five coins, counted: the terms grow for five rounds and then the code ends by itself */
uint32_t cc2lean_capped(uint32_t x) { uint32_t i = 0;
  while (i < 5 && x >= 1000) { uint32_t y = x | x >> 1; y |= y >> 2; y |= y >> 4; x = x - (y - (y >> 1)); i++; } return i; }
uint32_t cc2lean_capgate(const int8_t *p, uint32_t x) { if (*p < 0) return 0; uint32_t i = 0;
  while (i < 5 && x >= 1000) { uint32_t y = x | x >> 1; y |= y >> 2; y |= y >> 4; x = x - (y - (y >> 1)); i++; } return i; }
/* capgate with one, two and three more uses of the old value in a round */
#define CG(N, X) uint32_t cc2lean_##N(const int8_t *p, uint32_t x) { if (*p < 0) return 0; uint32_t i = 0; \
  while (i < 5 && x >= 1000) { uint32_t y = x | x >> 1; y |= y >> 2; y |= y >> 4; x = (x - (y - (y >> 1))) X; i++; } return i; }
CG(capa, ^ (x >> 13))
CG(capb, ^ (x >> 13) ^ (x >> 7))
CG(capc, ^ (x >> 13) ^ (x >> 7) ^ (x >> 19))
CG(capg, + (x >> 13))
CG(caph, + (x >> 13) + (x >> 7))
CG(capk, + (x >> 13) - (x >> 7) + (x >> 19))
#define CH(N, R) uint32_t cc2lean_##N(const int8_t *p, uint32_t x) { if (*p < 0) return 0; uint32_t i = 0; \
  while (i < R && x >= 1000) { uint32_t y = x | x >> 1; y |= y >> 2; y |= y >> 4; x = x - (y - (y >> 1)); i++; } return i; }
CH(capd, 6)
