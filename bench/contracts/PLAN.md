# Contract prover: working notes

`prove contract` takes a compiled module and a frozen contract and tries to prove the contract without help.
Run one: `python3 -m wasm2lean.contract FILE.wasm CONTRACT_DIR [--timeout 300] [-v]` (proof first, then the search for a
counterexample). It is not yet reachable as `wasm2lean prove contract`: that needs a dispatch line in `wasm2lean/__main__.py`
(`cmd_prove`), a file of release 0.3, so it waits for the merge.

## What a result says
`Dxx.fulfilled` in the generated `Proof.lean`: the bytes of the file decode to the module; the export has that function index;
`pre` can hold (the contract's own witness); and `Holds` (read it in `lean/Wasm2Lean/Contract/Statement.lean`): for every
intended input, host, ready instance and placement of the regions above `__heap_base`, the call returns from some fuel on, `post`
holds, and all bytes outside the regions and outside the listed parts of the module's own memory are unchanged. The row is
`unconditional` only if Lean accepts the file and the axioms are among propext, Classical.choice, Quot.sound. (When the kernel
runs out of memory Lean leaves the theorem behind as an axiom; the audit rejects that, see D26.)

**Open point:** the witness covers `pre`. That a ready instance with the regions placed exists is not a theorem yet; the
counterexample search only builds such stores in `#eval`. State it once for all modules (data segments inside `[0, hb)`,
regions fit below 2^32).

## Design
1. `build.py` compiles the shims with the flags of the cohort's kit; `run.py` measures (two at a time, 5 min, no retries);
   `search.py` looks for counterexamples; `results.py` writes the scorecard row.
2. `Contract/Term, Ops`: terms that denote numbers, simplifying constructors with proofs. `Mem`: the module's own memory plus
   regions at unknown addresses. `Exec`: symbolic executor that mirrors `execK`. `Sound*`: `sinv_ok`, its tree describes every
   run of `invoke`. The kernel repeats every run by evaluation (about 0.4 ms an instruction).
3. `Search`: untrusted compiled search. It decides branches by intervals and names the input that blocks it.
4. `Auto` (driver): splits on that input (scalar values, values at the upper end, bytes, region lengths; first the scalar that
   bounds a length), then proves `post` at each leaf. `Arith`: normal form for leaves, side conditions by `omega`.
5. `wasm2lean/counterexample.py`: Node on samples from other seeds and changed copies of them, the contract's own `pre`/`post`
   in Lean, then a fresh Node instance and the Lean model on the same input. All three must agree.

## Classes, in the order of work
The classes come from reading the contracts and from what stops the tool. No rule names a function.

| Class | Functions | Count |
|---|---|---|
| A. Bounded, small shapes: splits plus linear arithmetic | D02 D03 D05 D08 D09 D10 D17 D20 D23 D27 D29 D32 D37 D38 D39 D42 D43 D44 D48 D49 D50 | 21 |
| B. Bounded, leaves need more arithmetic: byte tables (D40 D46), division by a variable (D36), wide multiplication (D45 D47), CRC steps (D30) | D30 D36 D40 D45 D46 D47 | 6 |
| C. Splits chosen badly, or facts about contents needed (first zero byte, every byte at most 1) | D06 D22 | 2 |
| D. Kernel memory or time in one run or over many shapes | D01 D04 D11 D19 D26 D34 D41 | 7 |
| E. Table reads at a symbolic index | D25 D31 | 2 |
| F. Data structures and long loops: need invariants | D07 D16 D18 D21 D24 D28 D33 | 7 |
| G. Contradict their documentation | D12 D13 D14 D15 D35 | 5 |

## Next steps
1. **Byte tables (D40, D46):** both sides are functions of one byte or six bits. Abstract that value, then check all of its values
   by kernel evaluation. `ext8s`/`ext16s` have no normal-form lemma yet.
2. **D36:** the quotient `a / b` with variable `b`: add `b * (a / b) ≤ a < b * (a / b) + b` as facts like `mulFacts`, and the sign mask
   `(x >> 31) &&& y`.
3. **D32:** `head?` of a prefix followed by an unknown rest (`expandF` first, then `List.cons_append`). **D30:** closed goals with
   `Nat.repeat`; decide them before `simp` touches them.
4. **D06, D22:** when `rem` rules a split out, a region stays too short. Split `idx`, then `nb`; use `∀` facts on bytes from `List.all`.
5. **Kernel cost (D):** find which operation blows up in D26's run (`P_D26.run_0`); then superinstructions, or loop lemmas so that a
   length need not be enumerated (D34 has 65 lengths at up to 15 s each).
6. **E:** let the executor produce `T.rd` for read-only data.
7. **F:** invariant templates for loops over regions.
8. **D13:** 1.1 million intended inputs gave no counterexample; the inputs need more structure, not more time.

## State
Measured on 26 December 2026, two functions at a time, 5 minutes and 6 GB each, one attempt. Row: `wasm-dev.json`
(`agree` is copied from the earlier row, not measured again).

| Label | Functions | Count |
|---|---|---|
| Unconditional | all of class A | 21 |
| Contradicted, confirmed by Node and the Lean model | D12 D14 D15 D35 | 4 |
| Inconclusive | the others, D13 included | 25 |
| Restricted, conditional, unsupported | none | 0 |

- The last version was measured at 5 minutes on 28 functions: class A, D06 D22 D26 D30 D36 D40 D46. The heavy ones
  (D01 D04 D07 D11 D16 D18 D19 D21 D24 D25 D28 D31 D33 D34 D41 D45 D47) ran only with an earlier version at 60 seconds. **They
  need a run at 5 minutes with the present version** before the row is published.
- Slow proofs: D10 122 s, D32 105 s, D02 74 s, D17 63 s, D42 43 s. All others take under 20 s.
- For the 21 proved contracts the counterexample search ran 2,200 to 5,000 intended inputs each and found nothing.
- Traps on the way: `omega` can blow up on operations without a normal form (`fastByte` skips those); proofs made inside `simp`
  must not use hypotheses that `simp` brought into scope (`inSimp`); Meta code does not restore state on an exception (`safe`).
- Debugging: `W2L_LOG=file` writes notes as they happen, `W2L_TRACE=file` holds the goal of the running tactic, `W2L_TMAX` is the
  driver's own limit in seconds.
