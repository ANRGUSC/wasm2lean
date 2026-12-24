# Campaign 6: vector instructions, validation, mutable tables

Campaigns 1 to 4 left 24,481 commands of the official core suite skipped because
the semantics had no `v128`. This was the largest gap in what the lifter could read.
Raw data is in `bench/results/c6-*`. Machine: 2 cores, 7 GB of memory, Lean 4.37.1.

## Vector instructions (fixed-width SIMD)

All 235 fixed-width vector instructions have a semantics, are lifted and are checked by
the kernel. A vector is a `BitVec 128`. The syntax tree did not change: the decoder kept
these instructions as `Instr.other 0xFD sub imms`, and `VOp.ofOther` gives them meaning.

**Trusted change.** `Value.v128` and `ValType.denote` in `Basic.lean` and `Semantics.lean`,
16-byte loads and stores in `Memory.lean`, and `Simd.lean` (lane arithmetic). A NaN that a
lane operation produces is chosen by the host per lane, as for the scalar operations.

| Measurement | Run | Result |
|---|---|---|
| Official suite, both interpreters | `c6-spec`, `c6-spec-cps` | 51,864 pass, 0 fail, 13,665 skipped (before: 27,177 pass) |
| Official suite, linking semantics | regression step `spec-link` | 52,278 pass, 0 fail |
| Every instruction on random and boundary operands | `c6-simd-ops` | 372 exports, 183,240 vectors, 0 disagreements with V8 and wasmtime |
| SIMD track, dev | `c6-simd-dev` | 356 / 356 items, 143 modules of 31 programs |
| SIMD track, held-out, first touch | `c6-simd-heldout-first-touch` | **97 / 97** items, 35 modules of 8 programs |
| Published binaries, first touch | `c6-simd-ood` | **948 / 948** functions certified |
| Tampered claims | `c6-controls-simd` | 12 of 12 rejected at the expected theorem |

The published binaries were pinned by hash before any was lifted. They have no test
vectors here, so the unit is the certified function.

| Module | Bytes | Functions | Certified | Equations | Lean time (s) | Peak (MB) |
|---|---|---|---|---|---|---|
| `llhttp_simd` (undici 7.16.0, the HTTP parser of Node.js) | 54,202 | 52 | 52 | 2,030 | 254 | 2,734 |
| `webp_enc_simd` (@jsquash/webp 1.5.0) | 345,584 | 298 | 298 | 6,618 | 1,065 | 2,897 |
| `tfjs_simd` (TensorFlow.js) | 424,594 | 598 | 598 | 12,625 | 1,757 | 3,015 |

**A proof about vectorised code.** `lean/Showcase/VectorSum.lean` proves that the loop clang
18 `-O2` makes of `for (i = 0; i < n; i++) s += a[i]` (four lanes at a time, then a scalar
tail) returns the sum of the array for every `n`, does not trap and changes no state. It uses
the kernel only. The lane lemmas are in `lean/Wasm2Lean/SimdLemmas.lean`.

### What the tests found

- The first dev run agreed with V8 on 343 of 356 items. All 13 misses were NaN bits in the
  runner's imitation of x86, which did not recognise the per-lane opcode tags. The semantics
  allows either choice. The fix is in the test runner, not in a trusted definition.
- Two seeded bugs survived the official suite. One is no bug (`swizzle` with bound 17 in place of
  16 selects a zero either way). The other, a wrong rounding constant in `i16x8.q15mulr_sat_s`,
  is a real gap in the suite. `bench/simd_ops.py` was written for it and reports 63 disagreements.

### Limits

- Relaxed SIMD has no semantics.
- The held-out programs were written for this benchmark by the author of the lifter change,
  before the lifter was run on them. The published binaries are the independent check.
- `equiv` is weak on vector code. On the pair `vi_lanes` it proved 1 of 4 functions, and the
  pair `va_slp` was stopped after ten minutes. The corpus has no Rust programs with SIMD.
- NaN lanes are compared with V8 as arithmetic NaNs, not bit for bit.

## A validator, and validity as a theorem

`Wasm2Lean.validate : Module → Except Validate.Err Unit` decides the validation rules of the
specification on the decoded module (`lean/Wasm2Lean/Validate.lean`). It answers `unknown`
where it has no rule (GC types, exceptions, relaxed SIMD, atomics, several memories).

The kernel can evaluate it. `wasm2lean check --valid program.wasm` proves
`NAME.valid : validate NAME.module = .ok ()` next to the decode certificate. For
`llhttp_simd`, 54 KB, that takes 16 s.

| Measurement | Run | Result |
|---|---|---|
| Official suite, `assert_invalid` in scope | `c6-val` | all rejected; none undecided. The suite total is 54,129 pass, 0 fail (linking: 54,543) |
| Modules the suite instantiates | `c6-val` | 1,768 of 1,768 accepted |
| Mutated binaries against `wasm-tools validate`, first run | `c6-validate-fuzz` | 100,000 mutants, **1 disagreement** |
| The same after the fix, new seed | `c6-validate-fuzz-2` | 100,000 mutants, 0 disagreements (37,670 invalid and 23,165 valid on both sides) |

**The disagreement.** The decoder dropped the type written on a `select t`, so a module that is
invalid only because of that type was accepted. The syntax tree now keeps it, and also the element
type of a segment, which the official suite had shown to be missing. Neither affects execution.

**Trusted change.** `Elem.ty`, the argument of `Instr.select`, and the decoder cases that fill
them. The semantics does not use the validator.

### Limits

- Nothing is proved about valid modules yet (done since: [Campaign 7](CAMPAIGN7.md)). The missing theorem is that a valid module never
  reaches the outcome `invalid`.
- The mutants come from modules of at most 6,000 bytes and keep the section lengths.
  A module the decoder refuses counts as rejected, so malformed and invalid are not told apart.
- An invalid module usually fails at its equations before `--valid` can name the rule it breaks.

## References, tables and segments

`table.get/set/grow/size/fill/copy/init`, `elem.drop`, `memory.init`, `data.drop`, `ref.null`,
`ref.is_null` and `ref.func` have a semantics and are lifted. Rust binaries built with
wasm-bindgen use them for their `externref` table.

References are values (`Value.funcref`, `Value.externref`). Instances can share a table and
write to it, so an instruction on tables or segments goes to whoever manages the tables, as
`call_indirect` already could: `Host.table` next to `Host.indirect`. `Link.tableOp` carries them
out on the state of the linked program. Constant expressions may now contain `add`, `sub` and `mul`.

**Trusted change.** `Value`, `TOp` and `Host` in `Basic.lean` and `Semantics.lean`, `tableOp` and
`constRun` in `Link.lean`. The theorems on direct style, frames, fuel and call depth cover the
new instructions. No existing statement needed another hypothesis.

| Measurement | Run | Result |
|---|---|---|
| Official suite, linking semantics, both interpreters | `c6-tables-spec-link` | **59,668 pass, 0 fail**, 5,861 skipped (before campaign 6: 27,590 pass) |
| The 34 files that link instances | same | 5,744 of 6,720 pass, 0 fail (before: 761) |
| Official suite, one module at a time | regression step `spec` | 54,198 pass, 0 fail |
| Random programs on two live instances that share tables | `c6-table-ops` | 32,000 steps, 13,743 traps, 0 disagreements between both interpreters, V8 and wasmtime |
| Seeded bugs in `tableOp` | | 7 of 7 caught by the suite and, after the generator was sharpened, by the random programs |
| Tampered claims | `c6-controls` | 8 of 8 rejected |

### Published binaries

| Module | Bytes | Before | Now | Equations | Lean time (s) | Peak (MB) |
|---|---|---|---|---|---|---|
| `css_inline` (@css-inline/css-inline-wasm 1.0.1), first touch | 948,387 | | **1,643 / 1,643** | 18,562 | 2,095 | 3,954 |
| `ywasm` (ywasm 0.28.2, the Rust port of Yjs), first touch | 1,006,644 | | **1,377 / 1,377** | 31,522 | 3,452 | 3,208 |
| `rollup` (@rollup/wasm-node 5.0.2) | 589,500 | 1,999 / 2,010 | **2,010 / 2,010** | 17,185 | 2,600 | 3,238 |
| `magic_kernel` (@jsquash/resize 2.1.1) | 18,760 | 37 / 38 | **38 / 38** | 561 | 35 | 2,755 |

The two older third-party sets have no gap left: `c6-wild` 427 of 427 functions (before: 423) and
`c6-floats-ood` 2,543 of 2,543 (before: 2,542).

### Limits

- The host of a module on its own keeps the table private. There these instructions still answer
  `.unsupported`. This includes the WASI runner.
- A function that contains one gets no frame contract, trap condition or fuel bound. A contract
  would be vacuous under the private-table assumption, so the tool claims nothing.
- Growth beyond 10,000,000 entries fails. The specification lets growth fail.
- An element segment whose items are `global.get` is refused by the decoder (one module of the suite).

## Regression on the final semantics and lifter

Run at `989187c`, which was restacked after this ledger and the `--valid` option were added. The
sources of the semantics and the lifter are the same.

| Track | Result |
|---|---|
| Original corpus | dev 1,133 / 1,133, held-out 228 / 228 |
| Floats | dev 1,049 / 1,049, held-out 266 / 266 |
| SIMD | dev 356 / 356, held-out 97 / 97 |
| Several modules | dev 182 / 185, held-out 45 / 45, on the builds available here |
| WASI | held-out 42 / 42 on the builds available here |
| Controls and stress cases | all as expected |

The three misses are `global_chain`, which campaign 2 recorded. The four `bulk_shared` cases it
recorded with them now pass. Not everything could be built on this machine: the Rust targets cannot
be downloaded, and clang 23 emits table relocations that the installed `wasm-ld` 18 rejects. That
leaves out 16 of 58 multi-module builds and 6 of 20 held-out WASI builds. The Rust, large, fuzz,
property and WASI dev tracks were not rerun.

## What is still skipped in the official suite

Of 5,861 skipped commands, 1,284 are about the text format. The others need memory64 (about
2,000), several memories (about 890), GC types (about 780), typed function references (about 440)
or exceptions (about 100), or are relaxed SIMD. Another 189 link to a module that was skipped.
