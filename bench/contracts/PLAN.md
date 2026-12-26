# Contract prover: working notes

`prove contract` takes a compiled module and a frozen contract and tries to prove the contract without help.
Run one: `python3 -m wasm2lean.contract FILE.wasm CONTRACT_DIR [--timeout 300] [-v]` (proof first, then the search for a
counterexample). It is not yet reachable as `wasm2lean prove contract`: that needs a dispatch line in `wasm2lean/__main__.py`
(`cmd_prove`), a file of release 0.3, so it waits for the merge.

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
7. `wasm2lean/counterexample.py`: Node on samples from other seeds and changed copies of them, the contract's own `pre`/`post`
   in Lean, then a fresh Node instance and the Lean model on the same input. All three must agree.

@STATE@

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
- Debugging: `W2L_LOG=file` writes notes as they happen, `W2L_TRACE=file` holds the goal of the running tactic, `W2L_TMAX` is the
  driver's own limit in seconds. The line `steps [...]` in `lean.log` says where the time went.
