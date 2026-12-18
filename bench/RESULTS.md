# Benchmark results

All runs: Lean 4.37.1, 2 cores, 7 GB RAM. Raw data is in `bench/results/<run>/results.json`.

Commit ids below refer to this repository. The development history was rewritten once
before publication to drop vendored build artefacts (`node_modules`, `.lake`) and the
third-party binaries; source files and their order are unchanged. The run log
`bench/results/HELDOUT_TOUCHES.log` keeps the original ids and records the mapping.

## Corpus split (the 80/20 benchmark)

An item is one exported function with a test spec. It passes when it is lifted completely
(it and everything it can call), kernel-certified (decode certificate plus all its
equations accepted, axioms within `propext`, `Classical.choice`, `Quot.sound`), and the
reference semantics agrees with V8 on 16 generated vectors.

| Run | Commit | Modules | Items | Lifted | Certified | Agree with V8 | All three | Lean time |
|---|---|---|---|---|---|---|---|---|
| dev-01 (first full dev run) | 12c2063 | 355 | 1133 | 1133 | 1130 | 1133 | 99.74% | 466 s |
| dev-02 | c2e8af0 | 355 | 1133 | 1133 | 1133 | 1133 | 100% | 429 s |
| **heldout-first-touch** | 2f6f505 | 85 | 228 | 228 | 228 | 228 | **100%** | 102 s |
| dev-03 (after performance refactor) | f4475eb | 355 | 1133 | 1133 | 1133 | 1133 | 100% | 399 s |
| heldout-after-refactor | f4475eb | 85 | 228 | 228 | 228 | 228 | 100% | 97 s |

Totals at f4475eb: 7,853 equations over 71,209 Wasm instructions; 21,776 test vectors,
178 of them traps; no disagreement with V8.

The one dev-01 failure was the elaborator's heartbeat limit on a 650 KB byte-list
literal (a Zig `ReleaseFast` build with debug sections), fixed by writing bytes as
numeric literals and certifying large files without their custom sections.

Per configuration (items passing / items, dev + held-out at f4475eb):

| Family | Configuration | Dev | Held-out |
|---|---|---|---|
| C | clang 18 `-O0` | 158/158 | 32/32 |
| C | clang 18 `-O1` | 158/158 | 32/32 |
| C | clang 18 `-O2` | 158/158 | 32/32 |
| C | clang 18 `-Os -mbulk-memory` | 158/158 | 32/32 |
| C | `zig cc -O2` | 158/158 | 32/32 |
| C | binaryen `wasm-opt -O3` of the `-O0` build | 158/158 | 32/32 |
| Zig | `ReleaseSmall` | 29/29 | 4/4 |
| Zig | `ReleaseFast` | 29/29 | 4/4 |
| AssemblyScript | `asc -O0` | 31/31 | 7/7 |
| AssemblyScript | `asc -O3` | 31/31 | 7/7 |
| WAT | wabt | 65/65 | 14/14 |

Held-out programs: `c/{array_rev, atoi, bubble_sort, hash64, isqrt, leb128, outparams,
ringbuf, selection_sort, sum64, trap_paths, xtea}`, `as/{as_arith, as_primes}`,
`wat/{w_collatz, w_deep_br, w_globals, w_if_else, w_select}`, `zig/{z_static, z_struct}`.

### How to read the held-out number

- The split was frozen before the lifter ran on any corpus module, and the held-out
  modules were not built into Lean files, checked or tested until dev was at 100%.
- The author of the lifter also wrote all 111 programs. Held-out programs are therefore
  the same kind of code as dev programs. The number shows that nothing was tuned to
  individual dev programs; it does not show behaviour on other people's code. The
  third-party section below is the evidence for that.
- After the first touch the pipeline was refactored for speed and memory (prompted by
  the third-party set, not by any held-out failure) and both splits were re-run.

## Fuzzing (development aid, not part of the split)

300 random valid modules from binaryen's `wasm-opt --translate-to-fuzz`
(MVP + sign-ext + multivalue + bulk-memory + mutable-globals), run `fuzz-04`:

- 761 exported functions; every equation of every function reachable from them accepted
  (10,283 equations, 52,887 instructions). These modules use floats freely, so many
  summaries contain `.unsupported` leaves; the equations must still check.
- 4,410 vectors run; 654 hit a float instruction in the Lean semantics and were skipped;
  the other 3,756 agree with V8, 1,086 of them traps.
- 9 modules could not be differentially tested because their start function traps or
  uses floats.

## Third-party binaries (out of distribution)

27 modules shipped inside public npm packages: `hash-wasm` (C, 23 modules),
`es-module-lexer` and `cjs-module-lexer` (C, 3), `source-map` (Rust, 1), `xxhash-wasm`
(hand-written, 1). 427 functions. There are no test specs, so the unit is the function:
lifted completely and kernel-certified. Fetch them with `bench/wild_fetch.py`.

| | Functions certified | Lean time |
|---|---|---|
| First touch (2f6f505) | 274 / 427 (64.2%) | 1,422 s |
| After fixes (f4475eb) | 423 / 427 (99.1%) | 689 s |

First-touch failures were two whole modules:

- `source-map/mappings.wasm` (Rust, 48 KB, 67 functions, 22,784 instructions): all 67
  lifted, but Lean ran out of memory on the decode certificate. Cause: the byte literal
  was a left-nested chain of `++`, quadratic for the kernel. Now a single nested
  `unpackBytes` term; the module certifies in 145 s with the kernel-only certificate.
- `es-module-lexer/lexer.wasm` (86 functions): rejected by the parser because it uses
  SIMD. SIMD, threads and tail-call instructions are now decoded (without semantics);
  82 functions certify, 4 use `v128` values and are not lifted.

Every other module passed at first touch; the fixes made the arithmetic-heavy ones
about 4x faster (for example BLAKE2s 202 s to 53 s). The second row was obtained after
looking at this set, so it is not a held-out number.

| Module | Bytes | Functions | First touch | Lean s | After fixes | Lean s |
|---|---|---|---|---|---|---|
| cjs_module_lexer / lexer | 22369 | 49 | 49 | 61 | 49 | 40 |
| es_module_lexer / lexer | 30420 | 86 | rejected (SIMD) | - | 82 | 84 |
| es_module_lexer / lexer_minimal | 11404 | 49 | 49 | 26 | 49 | 24 |
| hash_wasm / adler32 | 1757 | 6 | 6 | 3 | 6 | 2 |
| hash_wasm / argon2 (a) | 7148 | 5 | 5 | 9 | 5 | 6 |
| hash_wasm / argon2 (b) | 7449 | 9 | 9 | 260 | 9 | 61 |
| hash_wasm / bcrypt | 16165 | 4 | 4 | 26 | 4 | 17 |
| hash_wasm / blake2s | 6731 | 8 | 8 | 202 | 8 | 53 |
| hash_wasm / blake3 | 11564 | 13 | 13 | 122 | 13 | 39 |
| hash_wasm / crc32 | 1183 | 7 | 7 | 2 | 7 | 2 |
| hash_wasm / crc64 | 1182 | 6 | 6 | 2 | 6 | 1 |
| hash_wasm / 13 further digests (index_esm_7 .. 20) | 81,441 total | 101 | 101 | 673 | 101 | 207 |
| hash_wasm / sm3 | 3891 | 7 | 7 | 6 | 7 | 4 |
| source_map / mappings (Rust) | 48526 | 67 | 0 (out of memory) | - | 67 | 145 |
| xxhash_wasm / xxhash | 3105 | 10 | 10 | 6 | 10 | 3 |

## Negative controls

On `lean/Showcase/GcdO2.lean`:

- one bit flipped inside the code section of `bytes`: `decode_eq` rejected by the kernel;
- a wrong value or a wrong argument in an equation: that equation rejected by the kernel;
- one bit flipped inside a custom section: still accepted. The decoder skips custom
  sections, so the certificate does not pin their bytes.

## What the numbers do not cover

- Floats, SIMD, threads, exceptions, GC: outside the semantics.
- Conformance of the semantics to the Wasm specification beyond these tests. The official
  spec test suite was not run.
- Termination: summaries are fuel-indexed.
- Rust-compiled code other than the one third-party module; emscripten output with a
  JavaScript runtime; modules larger than 48 KB.
- An independent kernel. `leanchecker` (a fresh replay through the same kernel) accepts
  the showcase modules; the bundled `lean4lean` could not read these `.olean` files and
  `nanoda` was not run.
