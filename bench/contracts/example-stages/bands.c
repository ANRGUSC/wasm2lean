/* Tables that are read at an index of many bits, among them tables in stages (bands.h is written by tables.py).
   clang -Os -fno-builtin --target=wasm32 -c bands.c -o bands.o
   wasm-ld --no-entry --gc-sections --strip-debug --export=cc2lean_Band --export=__heap_base bands.o -o bands.wasm */
#include "bands.h"

/* the record of a code: the first table says where the 128 codes with the same high bits begin in the second */
static const struct record *record_of(int code) {
  if (code < 0 || code >= 0x6000) return records;
  return &records[second[first[code >> 7] + (code & 127)]];
}
unsigned cc2lean_Band(int code) { return record_of(code)->bits >> 13 & 7; }
