/* The functions of this folder in one module, under the names that the contract prover looks for.
   clang -Os -fno-builtin -ffreestanding -fvisibility=default --target=wasm32 -c rounds.c -o rounds.o; wasm-ld --no-entry --gc-sections --strip-debug --export-dynamic
   --export=__heap_base rounds.o -o rounds.wasm */
#define ball_drop cc2lean_ball_drop
#include "ball_drop.c"
#define ctl_coins cc2lean_ctl_coins
#include "ctl_coins.c"
#define ctl_peel cc2lean_ctl_peel
#include "ctl_peel.c"
#define dice_reroll cc2lean_dice_reroll
#include "dice_reroll.c"
#define echo_count cc2lean_echo_count
#include "echo_count.c"
#define pond_days cc2lean_pond_days
#include "pond_days.c"
#define scarf_rows cc2lean_scarf_rows
#include "scarf_rows.c"
#define tile_square cc2lean_tile_square
#include "tile_square.c"
