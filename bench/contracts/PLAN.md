# Contract prover: working notes

`wasm2lean prove contract FILE.wasm CONTRACT_DIR` takes a compiled module and a contract and tries to prove the contract
without help: proof first, then the search for a counterexample. The guide for users is [docs/CONTRACTS.md](../../docs/CONTRACTS.md),
the test is `bench/test_contract.py`.

## What a result says
`Dxx.fulfilled` in the generated `Proof.lean`: the bytes of the file decode to the module; the export has that function index;
`Meetable` (`Contract/Witness.lean`): the premises can be met together, by the contract's own witness input, with an instance that
is ready for the call and has the regions in its memory; and `Holds` (`Contract/Statement.lean`): for every intended input, host,
ready instance and placement of the regions above `__heap_base`, the call returns from some fuel on, `post` holds, and all bytes
outside the regions and outside the listed parts of the module's own memory are unchanged. The row is `unconditional` only if
Lean accepts the file and the axioms are among propext, Classical.choice, Quot.sound.

`ready_exists` is stronger than the witness needs: such an instance exists for regions of any contents that fit below 2^32.
`Ready` says nothing about a declared maximum of the memory, so the instance has as many pages as the regions need.

## Design
1. `build.py` compiles the shims with the flags of the cohort's kit; `run.py` measures (5 min, 6 GB, no retries; one `lean` uses up
   to two cores, so `-j 1` on a shared machine); `search.py` looks for counterexamples; `agree.py` compares model and Node on the
   frozen samples; `results.py` writes the scorecard row.
2. `Contract/Term, Ops`: terms that denote numbers, simplifying constructors with proofs. `Mem`: the module's own memory plus
   regions at unknown addresses. `Exec`: symbolic executor that mirrors `execK`. `Sound*`: `sinv_ok`, its tree describes every
   run of `invoke`.
3. `Fast`: the same executor for the kernel (`runF = runC` is a theorem). Code becomes a closed term once, whose value the
   kernel keeps, so a loop body is not taken apart in every round: about 0.2 ms an instruction, a third of the former time and memory.
4. `Search`: untrusted compiled search. It decides branches by intervals and names the input that blocks it. It tries 4, 7, 10, …
   two-sided branches on a path and stops before the tree has 200 leaves.
5. `Auto` (driver): splits on that input, then proves `post` at each leaf. Order of splits: a scalar with one possible value; a
   scalar with a handful of values on which the code branches; the scalar that bounds a length and on which the code branches; the rest.
   Facts about all bytes of a region stay one hypothesis (`all_ofF`, `idx_ofF0/1`) and are used byte by byte where needed.
6. Leaves: `general` states a goal over fresh inputs with only the hypotheses about them, so that one proof serves all positions.
   `Enum`: a goal about at most four bytes is decided by the values of its largest one-byte parts (`c0(x) = 0..63 or 0xFFFF`, …), after
   sums, `/` and `%` are taken apart by bit fields. `Arith`: normal form with side conditions by `omega`.
7. `flatLeaf` (in `Auto`), for leaves with a division by an unknown, a product of two unknowns or a 64-bit product: words of input
   bytes and then every operation, from the inside out, get a name and one equation (`nameRaw`, `flatten`). Divisions split on the sign
   and bring the facts that make the quotient unique (`flat_div`, `flat_negmul`, `flat_iediv`). A product by a wide constant in
   the postcondition becomes the sum of the 32-bit products that the code has (`wideProducts`), and `if a < x then 1 else 0` after
   `a = (x + y) % M` becomes the carry (`carries`). Then `omega` proves words equal, and digits follow (`byWords`).
8. Splits that avoid cases: before more than 32 cases on one input, scalars that the code tests against zero are split into zero and
   not zero (`zeroSplit`). Conditions whose other side is impossible are not shown to the arithmetic (`hpf`).
9. `wasm2lean/counterexample.py`: Node on samples from other seeds and changed copies of them, the contract's own `pre`/`post`
   in Lean, then a fresh Node instance and the Lean model on the same input. All three must agree.

## State
Measured on 26 December 2026 at 7b068c6, one function at a time, 5 minutes and 6 GB each, one attempt. Row: `wasm-dev.json`.

| Label | Functions | Count |
|---|---|---|
| Unconditional | D02 D03 D05 D06 D08 D09 D10 D11 D17 D20 D23 D26 D27 D29 D32 D34 D37 D38 D39 D40 D41 D42 D43 D44 D46 D48 D49 D50 | 28 |
| Contradicted, confirmed by Node and the Lean model | D12 D13 D14 D15 D35 | 5 |
| Inconclusive | D01 D04 D07 D16 D18 D19 D21 D22 D24 D25 D28 D30 D31 D33 D36 D45 D47 | 17 |
| Restricted, conditional, unsupported | none | 0 |

- D01 D04 D07 D16 D19 D33 had their 5 minutes with an earlier version of the same day, not with 7b068c6.
- Slowest proofs: D34 181 s, D32 117 s, D06 84 s, D17 78 s, D02 68 s. The times of D32 varied between 105 s and 117 s; no proof is within 100 s of the limit.
- D13 is refuted by the sweep that puts every number near a power of two at every place of the shortest samples. It took 293 of 300 s.
  The contract's own notes name this input, and the author of the sweep had read them; the sweep itself knows nothing of CBOR.
- Model and Node agree on 9,989 of the 10,000 samples. On the other 11 (all D24) the model gave no answer, because the
  interpreter ran out of memory. No sample differs.

## What stops the others
| Functions | What is missing |
|---|---|
| D01 D04 D19 D22 | Loops whose length comes from the input, up to 65 × 65 shapes and more. Each shape is easy. They need one induction for `memcpy`, `memset`, `strlen` and "wait until the counter is n" instead of a case for each length |
| D16 | The same, with a sum of lengths as bound |
| D07 D18 D21 D24 D28 D33 | Not loops over byte regions: they free, parse or search linked data (JSON values and text, the lists of a CAN node, trees). A loop invariant over bytes does not help. They need an invariant on the shape of the heap, or a bound on shapes far below the contract's |
| D25 D31 | Table read at a symbolic index (Unicode tables). `T.rd` exists as a term, the executor does not make it yet |
| D30 | CRC table at a symbolic index, 2^24 inputs. As D25, and then `Enum` on the 16-bit state by its linear structure |
| D36 | Division by a variable: needs uniqueness of the quotient (`b * q ≤ a < b * q + b`) with products as unknowns |
| D45 D47 | 64 × 64-bit multiplication from 32-bit halves. Branch `contracts/prove-wide` proves the low 64 bits of D47 (equal remainders replaced by one unknown). The high half needs the two 32-bit words as unknowns before `omega` sees the three carries |

## Next steps, by yield
1. **Loop induction in the executor (D01 D04 D19 D22, and time for D34 D06).** Run the body once with a symbolic round number `i`,
   compare the state before and after, and guess for every local and byte `a + s * i` (or "copied up to i"); check by one more symbolic
   run that the guess is kept. Needs a variable for `i` in `rho`, regions with a symbolic split point, and a rule for `loopS` in `Sound3`.
2. **D47, D45:** see above. **D36:** facts for quotients as in `mulFacts`.
3. **Symbolic table reads (D25 D30 D31).**

## Traps on the way
- `omega` can blow up on operations without a normal form (`general` and `fastByte` skip those); proofs made inside `simp`
  must not use hypotheses that `simp` brought into scope (`inSimp`); Meta code does not restore state on an exception (`safe`).
- Asking the kernel to compute in the current environment waits for all proofs in the background: `compEnv` keeps the first one.
- The kernel may take a wrong turn on `(BitVec.ofNat 8 t).toNat = t % 256` for large `t`; use the lemma `toNat_ofNat`.
- `simp` leaves metadata in terms, which hides `ite` from `getAppFnArgs`: `dropMD`.
- Many cases fill the memory: `finish` puts the metavariable context back after each case. The kernel checks in the background, one
  theorem after the other, and may lag minutes behind the driver: a run can time out with all cases done (`W2L_SYNC=1` shows its times).
- `instantiateMVars` reduces `(?m := fun x => p) e` and puts `e` back everywhere. `nameAll` keeps its names behind `id`.
- A `match` on some constructors costs the kernel three times as much as the recursor (`pop32`, `getR` in `Fast`).
- `g.rewrite` and `g.generalize` compare up to computation and can hang on sums of bytes: `rwSyn`, `nameAll` compare the form only.
- Debugging: `W2L_LOG=file` writes notes as they happen, `W2L_GOALS=1` the goals too, `W2L_TRACE=file` holds the goal of the running tactic, `W2L_TMAX` is the
  driver's own limit in seconds. The line `steps [...]` in `lean.log` says where the time went.
