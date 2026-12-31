/* The lamp of a radio dial: its colour says who may use the step that the dial shows (dial.h is written by dial.py).
   clang -Os -fno-builtin --target=wasm32 -c dial.c -o dial.o
   wasm-ld --no-entry --gc-sections --strip-debug --export=cc2lean_Dial --export=__heap_base dial.o -o dial.wasm */
#include "dial.h"

/* 0xBBGGRR for each owner; a step that nobody owns has no light */
static const unsigned lamp[11] = {0x000000, 0x0000FF, 0x00FF00, 0xFF0000, 0x00FFFF, 0xFF00FF, 0xFFFF00, 0xFFFFFF, 0x0080FF, 0x808080, 0x400040};

/* sets the lamp, and answers whether the step is on the dial */
unsigned cc2lean_Dial(unsigned step, unsigned *light) {
  if (step >= 98304) { *light = 0x202020; return 0; }
  *light = lamp[sheet[page[step >> 7]][step & 127].owner];
  return 1;
}
