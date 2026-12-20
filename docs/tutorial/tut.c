/* The C file of docs/TUTORIAL.md. */
#include <stdint.h>

/* a + b, or the largest value when the sum does not fit */
uint32_t sat_add(uint32_t a, uint32_t b) {
    uint32_t s = a + b;
    return s < a ? UINT32_MAX : s;
}

/* the middle of [lo, hi], written so that it cannot overflow */
uint32_t midpoint(uint32_t lo, uint32_t hi) {
    return lo + (hi - lo) / 2;
}

/* division that is defined for every input */
int32_t safe_div(int32_t a, int32_t b) {
    if (b == 0) return 0;
    if (a == INT32_MIN && b == -1) return INT32_MAX;
    return a / b;
}

/* division as most people write it */
int32_t plain_div(int32_t a, int32_t b) {
    return a / b;
}

uint32_t gcd(uint32_t a, uint32_t b) {
    while (b != 0) { uint32_t t = a % b; a = b; b = t; }
    return a;
}

/* writes n bytes through a pointer */
void fill(uint8_t *buf, uint32_t n, uint8_t v) {
    for (uint32_t i = 0; i < n; i++) buf[i] = v;
}
