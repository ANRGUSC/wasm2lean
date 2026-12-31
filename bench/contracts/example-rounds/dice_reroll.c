#include <stdint.h>

/* Board game: redraw until the top three bits name a face of a die (0..5). */
uint32_t dice_reroll(uint32_t seed)
{
    while ((seed >> 29) >= 6u)
        seed = seed * 1664525u + 1013904223u;
    return (seed >> 29) + 1u;
}
