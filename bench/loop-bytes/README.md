# Byte-level loop equivalence control

Two different WASI-independent WebAssembly modules expose `twice_count`.
A doubles the accumulator increment on each iteration. B increments by one
and doubles the result at the end. For every 32-bit input they agree at the
same fuel (including running out) and return the same result with unchanged
memory and world when each has independently sufficient fuel. The two
inequalities explicitly account for function entry and the final loop guard.

Run from a repository checkout with the pinned Lean runtime built and
`npm ci` run in `tools/`:

```sh
sh bench/loop-bytes/run.sh
```

A second pair stores a byte at each accumulator position via distinct address
calculations. Its proof establishes equality of the entire result at every
common fuel value, including any memory writes before trapping. It does not
claim independent sufficient fuel for this second pair.

The script rebuilds all four pinned Wasm inputs, checks their byte digests
and both decoding and function certificates, then kernel-checks the manual
relational proof with standard Lean axioms. It is a reusable regression
control, not a completed entry from the 3,493 frozen pairing benchmark or
evidence that invariant generation is automated.
