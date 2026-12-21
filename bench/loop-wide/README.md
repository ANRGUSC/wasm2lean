# Nine-live-operand exact-byte loop control

The bounded correspondence search now proposes up to 24 typed mappings for
loops with at most 48 live operands. It preserves the prior exhaustive order
when there are at most six. Larger loops start from type/use-count matches
and explore neighbors. No mapping is credited unless the generated theorem
checks in Lean with the standard axiom set.

The fixture builds three pinned Wasm files with no compiler dependency. The
first two use nine live loop operands, with one counter and eight accumulators
permuted across builds. The checker found the actual permutation on its first
attempt. It proved exact whole-result equality both at common fuel and at
independently sufficient fuel, using a newly checked unsigned-countdown rank.
The stronger theorem has no extra premise besides achieving both stated fuel
bounds. It does not claim a small absolute bound for every 32-bit input.

The changed loop certified its individual lift but no equivalence candidate
passed. A separate Lean witness shows different outputs on input 1 at fuel 3:
240 versus 232. Search failure by itself is not an inequivalence result.

The three controls are synthetic and do not add to the 3,493 frozen comparisons.
As a negative transfer check, both original O1/O3 `n_iter` Rust byte hashes
were reproduced and certified, then all seven frozen looping pairs were
attempted. Six were outside the simple recipe and the remaining pair
(`take_while_lt`) did not prove either variant. No frozen coverage increased.

```sh
W2L_WIDE_WORK=/absolute/path/to/evidence sh bench/loop-wide/run.sh
```

The Rust reproduction uses the original build's output basenames
`n_iter__rustc-O1.wasm` and `n_iter__rustc-O3.wasm`. Renaming the compiler
output before building changes the raw bytes, so the workflow always checks
the original SHA-256 gates and does not substitute a semantically similar file.
