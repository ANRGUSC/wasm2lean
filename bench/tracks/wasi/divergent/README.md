# Programs on which the reference runtimes disagree

WASI preview 1 leaves three things to the embedder, and Node (`uvwasi`) and wasmtime
chose differently.  These programs were taken out of the track before its split was
frozen, because "agrees with both reference runtimes" has no meaning for them.

| program | what it does | Node 22 | wasmtime 45 |
|---|---|---|---|
| `d_badptr.wat` | `fd_write` with a vector, then a buffer, outside the memory | errno 21 (`EFAULT`), nothing written | trap `Pointer out of bounds` |
| `d_grow_oob.wat` | the same before a `memory.grow` makes the pointer valid | errno 21 | trap |
| `d_clock_badid.wat` | `clock_time_get` with clock id 77 | errno 28 (`EINVAL`) | trap `Invalid enum value` |
| `c_exitcodes exit 255` | `proc_exit(255)` | exit status 255 | error: status outside `[0, 126)` |

The model of `lean/Wasm2Lean/Wasi.lean` can be run either way (`w2lwasi --strict`
turns a refused pointer or enumeration value into a trap); `bench/wasi.py divergent`
runs every program here both ways and compares each with the runtime of the same kind.
