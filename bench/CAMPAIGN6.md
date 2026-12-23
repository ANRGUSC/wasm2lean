# Campaign 6: vector instructions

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
