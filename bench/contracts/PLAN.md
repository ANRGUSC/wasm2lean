# Contract prover: working notes

`wasm2lean prove contract FILE.wasm CONTRACT_DIR` takes a compiled module and a contract and tries to prove the contract
without help: proof first, then the search for a counterexample. The guide for users is [docs/CONTRACTS.md](../../docs/CONTRACTS.md),
the test is `bench/test_contract.py`.

## What a result says
`Dxx.fulfilled` in the generated `Proof.lean` is `Fulfilled` (`Contract/Witness.lean`): the bytes of the file decode to the module, which has
no start function; the export has that function index; `Meetable`: the premises can be met together, by the contract's own witness input,
with an instance that is ready for the call and has the regions in its memory; and `Holds` (`Contract/Statement.lean`): for every intended input, host with
`indirect = none`, ready instance and placement of the regions above `__heap_base`, the call returns from some fuel on, `post` holds, and all bytes
outside the regions and outside the listed parts of the module's own memory are unchanged.

`Ready` has a parameter `Assume`: the mutable globals and whether the data segments have to hold their start values. Everything not named there is an
unknown of the run. The driver starts with nothing assumed. When the symbolic run meets an unknown start value, it adds that one and starts again (`needOf`,
`checkNeed` in `Auto`). A needed data segment makes the row `start-data`; a global makes it `conditional`, unless it is a stack pointer that
every function puts back and the module imports no function (`restores` in `Contract/Check.lean`). An import can call back while the pointer is lower, which that walk does not follow. The row lists the premises. `outside` in the same file decides what the class
`start-data` refuses, and a `conditional` row has its reasons under `not_start_data`. The driver doesn't know the class: it is a reading of `Assume`.

The label comes from `lean/CheckContract.lean` (`Contract/Check.lean`), a second process that loads nothing of the contract's syntax. It decodes the file
itself, compares the exact type of the theorem with the file and `contract.json`, has the kernel check every constant, and collects the axioms.

`ready_exists` is stronger than the witness needs: such an instance exists for regions of any contents that fit below 2^32.
`Ready` says nothing about a declared maximum of the memory, so the instance has as many pages as the regions need.

## Design
1. `build.py` compiles the shims with the flags of the cohort's kit (`--check wasm-dev-modules.json` compares every module with the committed hashes, `--write` made that file); `run.py` measures (5 min, 6 GB, no retries; one `lean` uses up
   to two cores, so `-j 1` on a shared machine); `search.py` looks for counterexamples; `agree.py` compares model and Node on the
   frozen samples; `results.py` writes the scorecard row. The 5 minutes hold for all stages of a function together (`contract.Clock`,
   `counterexample.decide`); `run.py` does them all, `search.py` alone is for a search without a proof attempt. Rows hold ids and kinds of failure only. What the prover said and any input that
   breaks a contract stay in the output folder: keep that outside the repository.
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

## Refutations
`refute_contract` (`Contract/Refute.lean`) proves `<id>.refuted : Refuted …` (`Contract/Refuted.lean`) from one input: the negation of
`Holds` for every `Assume` and every `own`. It runs the input through the executor with every scalar and byte fixed, has the kernel
repeat the run as for a case of a proof, and has it compute `post` on the outcome (`Job.closed`). `breaks` states that as `<id>.breaks`, and `Breaks.refuted` joins it with `Holds` at
the new instance of `ready_exists_all`. `Check.lean` has a mode `refuted`. `counterexample.contradict` takes a given input
(`CC2LEAN_COUNTEREXAMPLES`) or the one that `find` found; `search.py` writes `lean_refuted`, `refute_seconds`, `refute_rss_mb` into its
rows and `results.py` copies them.
`wasm-dev-refuted.json` has the rows of `search.py` for the five conflicts at 71946a2: all five refuted and accepted by the separate check,
9 to 20 s and 1.7 to 2.6 GB each, runs of 136 to 32,576 instructions. Four inputs were given, one came from the search.

One kernel run for the whole input: about 0.8 s and 80 MB per 1,000 instructions on byte loops on top of 3 s and 1.5 GB, so the limit
of the check (5.5 GB) is reached near 50,000 instructions. Not built: pieces. Two routes: cut at loop heads (`loopS` with `f + n`
rounds equals `loopS` with `f` rounds from the state after `n` rounds that end in `br 0`), or run the small-step machine of
`Sim/Machine.lean`, where `invoke_run` and `Ends.unique` give the refutation without any argument about fuel and a trap is an
outcome like any other. Also not built: a run that traps, and a run that depends on the placement (the proof is for all placements).

## State
Row: `wasm-dev.json`, scorecard 1.1, commit 0e1578f of `multi-agent`, 31 December 2026: 300 s for all stages together, 6 GB, 2 cores, one
attempt, the separate check included. All 50 functions ran on hosted runners ([run](https://github.com/bkrishnamachari/cc2lean-runs-dec26/actions/runs/52961843624)), D12 to D15
from given inputs.

| Label | Functions | Count |
|---|---|---|
| Unconditional | D01 D03 D04 D05 D06 D08 D09 D10 D11 D17 D20 D27 D29 D32 D36 D37 D38 D39 D41 D42 D43 D44 D47 D48 D49 D50 | 26 |
| Start-data: the data segments are in memory as in the file | D02 D23 D26 D30 D34 D40 D46 | 7 |
| Contradicted, the negation proved in Lean | D12 D13 D14 D15 D35 | 5 |
| Inconclusive | D07 D16 D18 D19 D21 D22 D24 D25 D28 D31 D33 D45 | 12 |
| Conditional, restricted, unsupported | none | 0 |

- 12 of the 26 unconditional ones have one premise, that the stack pointer has its start value: D01 D08 D11 D20 D29 D32 D36 D41 D42 D47 D48 D49. The others have none.
- Slowest proofs: D01 168 s, D34 158 s, D32 99 s, D17 75 s, D02 65 s. Closest to the memory limit: D30, 5,610 MB of 6,144 here and up to 6,113 in other runs.
- D19 and D22 are open in this row. With the prover of the next step (d6c96f8) they are proved for all lengths at once, D19 `unconditional` and D22 `start-data`, and no other label
  changes ([run of all 50](https://github.com/bkrishnamachari/cc2lean-runs-dec26/actions/runs/52957275804)). The row is measured again after the merge.
- `agree` is copied from the older row, see its last point.

### The older row
The row before this one was measured on 26 December 2026 at 69f617b (24 unconditional, 6 with a premise on the data segments, 5 contradicted, 15 inconclusive). It is in the history of
`wasm-dev.json`. It said `conditional` for D02 D23 D26 D34 D40 D46, whose theorems have the premise that `start-data` stands for now.

- After the measurement the check for a stack pointer got one more rule: a tail call counts as leaving the function (`runAI`). The modules of the cohort
  are compiled without tail calls, so no row changes; they were not measured again.
- At 30f481b, before the review of PR #31, the row said 30 unconditional. The label didn't say that some of these theorems held only for the start
  values of the data segments. Six of the 30 became conditional: D02 D23 D26 D34 D40 D46. Each reads its data segments. The other 24 are proved again, now for any start values except the stack pointer's.
- For the 15 inconclusive ones only the proof attempt ran at this commit, not the search for a counterexample. For the five contradicted ones both ran, and no proof attempt succeeded.
- Model and Node were compared at an earlier version, 7b068c6, and not again; the semantics have not changed since: they agree on 9,989 of the 10,000 samples. On the other 11
  (all D24) the model gave no answer, because the interpreter ran out of memory. No sample differs.

## What stops the others
| Functions | What is missing |
|---|---|
| D16 | Eight lengths with a sum of at most 128, which no number of cases covers. It stops earlier, at a leaf that compares 256 bytes. D04, D19 and D22 stood here for their lengths too; see step 1 below |
| D07 D18 D21 D24 D28 D33 | They free, parse or search linked data (JSON values and text, the lists of a CAN node, trees). The contracts do bound the structures (8 nodes, 16 elements), but the number of shapes within the bound is combinatorial, so unrolling does not reach it. They need an invariant on the shape of the heap |
| D25 D31 | Tables of 300 kB read at an index that a path condition bounds. `Lay.tabAt` takes a bound from the form of the address only. Not measured since tables became terms |
| D45 | The search does not finish: terms of repeated 64-bit products grow without sharing. They need names in the executor, as `nameAll` gives them to the leaves |

## Since the older row
D01 (`unconditional`) and D30 (`start-data`, because its result is read from a table there) are proved and accepted by the separate check.
- D01: `contracts/prove-chain` (a wait loop is one run with one exit per round), and a scalar for which the facts leave one value gets that value. Before, a value above
  400 was not used: the driver tried small values and came back to the same scalar, 54 levels deep.
  Its data segment is a text that is compared with itself: `steersOnly` finds that every way through it has the same outcomes, so the theorem doesn't assume it.
- D30: constant tables at an unknown index (`T.rd`, `Lay.tabAt`, `tab_ok`) and truth tables at the leaf (`truthLeaf`). The table is linear over exclusive or, which `TV.tabLin` uses.

## Next steps, by yield
1. **More loops for all lengths (D16, and time for D34 D06).** The rule and the tactic exist (`Loop`, `LoopTac`, see "Loops of any length" in the guide):
   a second, shallow prover beside the executor, because a region of `Lay` is a list of known length. Memory is a function from addresses to bytes there
   (`ups` one store, `fil` a filled part of symbolic length). `Auto` calls it through `Job.tryWhole`: too many cases (`manyCases`), slow cases, or a failure. D04, D19 and D22 prove this way,
   D22 with a scan (`List.idxOf` is the bound, `firstOf?`) and its data segment as facts. Missing for others: stores of words, accumulators, scans for several marks.
2. **Tables with an index bounded by the path (D25 D31).** Both prove `start-data` with the prover after this row: "Tables in stages" and "Contracts with thousands of sorted runs" in the guide. The row does not have them yet.

## Traps on the way
- `omega` can blow up on operations without a normal form (`general` and `fastByte` skip those); proofs made inside `simp`
  must not use hypotheses that `simp` brought into scope (`inSimp`); Meta code does not restore state on an exception (`safe`).
- Asking the kernel to compute in the current environment waits for all proofs in the background: `compEnv` keeps the first one.
- The kernel may take a wrong turn on `(BitVec.ofNat 8 t).toNat = t % 256` for large `t`; use the lemma `toNat_ofNat`.
- `simp` leaves metadata in terms, which hides `ite` from `getAppFnArgs`: `dropMD`.
- Many cases fill the memory: `finish` puts the metavariable context back after each case. The kernel checks in the background, one
  theorem after the other, and may lag minutes behind the driver (`W2L_SYNC=1` shows its times). `prove contract` therefore sets `W2L_LATER`, which leaves
  this to the separate check, on two threads. Don't set it for `decide +kernel`, whose failure steers the search.
- `instantiateMVars` reduces `(?m := fun x => p) e` and puts `e` back everywhere. `nameAll` keeps its names behind `id`.
- A `match` on some constructors costs the kernel three times as much as the recursor (`pop32`, `getR` in `Fast`).
- `g.rewrite` and `g.generalize` compare up to computation and can hang on sums of bytes: `rwSyn`, `nameAll` compare the form only.
- A proof kept for later use (`known` in `LoopTac.om`) can name an auxiliary theorem that went away with a trial run. The separate check then refuses the whole proof. A cached proof is used only while its theorems exist.
- In a `do` block, `if c then a; b` puts `b` under the condition. This hid a failed loop summary (the loop was unrolled instead, up to 4 GB) and lost a case. One statement a line.
- Disequalities of the path (`n ≠ 1`, `n ≠ 2`, ...) double the time of `omega` each: unrolling a loop with an open length ends after about ten rounds.
- `omega` knows no sign of `2 ^ k` for an unknown `k`: `LoopTac` adds `0 < 2 ^ k` for each one. `W2L_LOOPS=only` and `never` choose the route.
- Debugging: `W2L_LOG=file` writes notes as they happen, `W2L_GOALS=1` the goals too, `W2L_TRACE=file` holds the goal of the running tactic, `W2L_TMAX` is the
  driver's own limit in seconds. The line `steps [...]` in `lean.log` says where the time went.
