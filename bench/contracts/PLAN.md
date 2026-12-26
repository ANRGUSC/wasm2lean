# Contract prover: working notes

`wasm2lean prove contract` takes a compiled module and a frozen contract and tries to prove the
contract without help. Work in progress; the numbers at the end are the current state.

## Design
1. `bench/contracts/build.py` compiles the shims with the flags of the cohort's kit.
2. `lean/Wasm2Lean/Contract/Term.lean`, `Ops.lean`: terms that denote numbers, and simplifying constructors with proofs.
3. `Mem.lean`: memory as the module's own part plus argument regions at unknown addresses.
4. `Exec.lean`: a symbolic executor that mirrors `execK` clause by clause. `Sound*.lean`: `sinv_ok`, its tree describes every
   run of `invoke`.
5. `Search.lean`: untrusted compiled search. It decides branches by intervals and names the inputs that need a case split.
