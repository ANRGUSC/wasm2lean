/* Tables in stages, read at an index of many bits (bands.h is written by tables.py).
   clang -Os -fno-builtin --target=wasm32 -c bands.c -o bands.o
   wasm-ld --no-entry --gc-sections --strip-debug --export=cc2lean_Band --export=__heap_base bands.o -o bands.wasm
   For the tests of what must not be proved, the same with functions that write:
   clang -Os -fno-builtin --target=wasm32 -DOPEN -c bands.c -o open.o
   wasm-ld --no-entry --gc-sections --strip-debug --export=cc2lean_Band --export=cc2lean_Late --export=cc2lean_Past --export=poke --export=__heap_base open.o -o open.wasm */
#ifdef OPEN
#define TABLE static
#else
#define TABLE static const
#endif
#include "bands.h"

/* the record of a code below `end`: the first table says where the 128 codes with the same high bits begin in the second */
static inline unsigned band_of(int code, int end) {
  const struct record *r = records;
  if (code >= 0 && code < end) r = &records[second[first[code >> 7] + (code & 127)]];
  return r->bits >> 13 & 7;
}
unsigned cc2lean_Band(int code) { return band_of(code, 0x6000); }

#ifdef OPEN
/* anyone may change an entry between two calls */
void poke(unsigned at, unsigned short to) { second[at % 1024] = to; first[at % 192] = to; records[at % 12].bits = to; }
/* changes an entry itself before it reads */
unsigned cc2lean_Late(int code) { second[5] = 3; return band_of(code, 0x6000); }
/* 96 stretches of codes more than the first table has entries for */
unsigned cc2lean_Past(int code) { return band_of(code, 0x9000); }
#endif
