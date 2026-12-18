// @export bs_fill(u200,r:1:9)
// @export bs_test_after(u200,r:1:9,u255)
static unsigned bits[8];
static void clear(void) { for (int i = 0; i < 8; i++) bits[i] = 0; }
static void set(unsigned i) { bits[i >> 5] |= 1u << (i & 31); }
static int test(unsigned i) { return (bits[i >> 5] >> (i & 31)) & 1; }
static unsigned count(void) { unsigned c = 0; for (int i = 0; i < 8; i++) { unsigned x = bits[i]; while (x) { x &= x - 1; c++; } } return c; }
unsigned bs_fill(unsigned n, unsigned step) { clear(); for (unsigned i = 0; i < n; i += step) set(i); return count(); }
int bs_test_after(unsigned n, unsigned step, unsigned q) { clear(); for (unsigned i = 0; i < n; i += step) set(i); return test(q); }
