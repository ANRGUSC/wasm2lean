/* A map drawn from two constant tables (cells.h is written by cells.py), read at a place of 17 bits.
   clang -Os -fno-builtin --target=wasm32 -c cells.c -o cells.o
   wasm-ld --no-entry --gc-sections --strip-debug --export=cc2lean_Cell --export=cc2lean_Touch --export=cc2lean_Near --export=__heap_base cells.o -o cells.wasm
   For the tests of what must not be proved, the same with functions that write:
   clang -Os -fno-builtin --target=wasm32 -DOPEN -c cells.c -o open.o
   wasm-ld --no-entry --gc-sections --strip-debug --export=cc2lean_Cell --export=cc2lean_Pave --export=cc2lean_Below --export=dig --export=__heap_base open.o -o open.wasm */
#ifdef OPEN
#define TABLE static
#else
#define TABLE static const
#endif
#include "cells.h"

/* the cell in a column of a line; 99 below the last line */
static inline unsigned look(unsigned line, unsigned column, unsigned lines) {
  return line < lines ? picture[drawn[line] * 520 + column] : 99;
}
/* a place is 512 times the line, plus the column */
unsigned cc2lean_Cell(unsigned place) { return look(place >> 9, place & 511, 192); }

#ifndef OPEN
/* Two functions that read a table and do not let its value matter: they hold for any contents of it. */
static const unsigned char warm[12] = {3, 1, 4, 1, 5, 9, 2, 6, 5, 3, 5, 8};
unsigned cc2lean_Touch(unsigned key) {
  if (key < sizeof warm) (void)*(const volatile unsigned char *)&warm[key];
  return key >> 3;
}
unsigned cc2lean_Near(unsigned at, unsigned end) {
  if (*(const volatile unsigned char *)&picture[at] == 200) return end - at;
  __asm__ volatile("");
  return end - at;
}
#else
/* anyone may change a cell between two calls */
void dig(unsigned at, unsigned char to) { picture[at % sizeof picture] = to; }
/* changes a cell itself before it reads */
unsigned cc2lean_Pave(unsigned place) { picture[3 * 520 + 5] = 1; return cc2lean_Cell(place); }
/* asks for 40 lines more than `drawn` has */
unsigned cc2lean_Below(unsigned place) { return look(place >> 9, place & 511, 232); }
#endif
