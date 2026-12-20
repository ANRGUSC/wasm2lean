# Exact Rust development proofs: n_iter

Two manual proofs on the **pre-existing frozen development** program
`rust/n_iter`, compiled with Rust 1.97.0. The script retains custom sections
and refuses any binary differing from its recorded raw SHA-256 before
checking the decoding and reachable function equations.

- `EvenPair.identical_fuel`: the O1 and O3 `sum_even` exports produce the
  same complete outcome for all common fuel values, arbitrary 32-bit
  arguments, and the same initial memory, globals, and modeled world.
  This compares the compiler's unrolled and scalar remainder loops across
  different local assignments. The independent sufficient-fuel claim is
  still open; this theorem is not counted in that stronger loop denominator.
- `AnyAllFull.any_all_correct`: the loop-free O3 `any_all` export returns
  normally at every positive fuel and preserves the initial state. Its
  exact result encodes nonzero input, whether all low eight bits are set,
  and the sum of all 32 input bits. This is a specified functional proof
  against the compiled module, not a test of a few inputs.

```sh
rustup toolchain install 1.97.0 --profile minimal --target wasm32-unknown-unknown
(cd tools && npm ci)
(cd lean && lake build Wasm2Lean)
W2L_RUST_WORK=/absolute/path/to/evidence sh bench/rust-frozen/run.sh
```

This does not change any frozen dataset or prove general coverage for unseen
Rust programs. Independently replay these artifacts using the existing
`bench/nanoda.py` with the same evidence directory.
