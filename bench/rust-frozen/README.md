# Exact Rust development proofs

Manual proofs on two **pre-existing frozen development** programs,
`rust/n_iter` and `rust/n_assert`, compiled with Rust 1.97.0. The script retains custom sections
and refuses any binary differing from its recorded raw SHA-256 before
checking the decoding and reachable function equations.

- `EvenPair.identical_fuel`: the O1 and O3 `sum_even` exports produce the
  same complete outcome for all common fuel values, arbitrary 32-bit
  arguments, and the same initial memory, globals, and modeled world.
  This compares the compiler's unrolled and scalar remainder loops across
  different local assignments.
- `EvenPair.independent_sufficient`: for that same frozen Rust pair, the
  results agree even at independent budgets, provided both are at least
  `1 + max(n / 4, n % 4)` for the unsigned 32-bit input. A kernel-checked
  ranking proof handles the unrolled main loop and the scalar remainder,
  after which the general fuel-stability lemma transfers the result between
  budgets. Both exact executions are proved not to exhaust fuel above that
  bound; this is one manually completed pair, not automatic Rust coverage.
- `AnyAllFull.any_all_correct`: the loop-free O3 `any_all` export returns
  normally at every positive fuel and preserves the initial state. Its
  exact result encodes nonzero input, whether all low eight bits are set,
  and the sum of all 32 input bits. This is a specified functional proof
  against the compiled module, not a test of a few inputs.

- `ArrayProof.exact_array_result`: the loop-free O3 `array_from` export
  reads a big-endian 32-bit value at length four if its four bytes fit,
  traps with the original state when those bytes do not fit, and returns
  the specified 0x09090909 default at every other length without reading
  memory. This holds on the exact compiled module for every address and
  length, arbitrary initial bytes, and any positive fuel. This is not a
  blanket no-trap assertion.

```sh
rustup toolchain install 1.97.0 --profile minimal --target wasm32-unknown-unknown
(cd tools && npm ci)
(cd lean && lake build Wasm2Lean)
W2L_RUST_WORK=/absolute/path/to/evidence sh bench/rust-frozen/run.sh
```

This does not change any frozen dataset or prove general coverage for unseen
Rust programs. Independently replay these artifacts using the existing
`bench/nanoda.py` with the same evidence directory.
