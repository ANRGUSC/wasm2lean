# Campaign 3 evidence gates

Baseline: `d73caa50567f411e60aa49a39dfe4360dea76e4f`. The Campaign 2
first-touch records, item/split identities, comparison meaning, and per-case
resource bounds remain unchanged. New runs are repeats, not new first touches.

| Track | Frozen target | Current evidence |
|---|---|---|
| WASI held-out | 62 cases with complete lift, certificate, and runtime agreement | 62/62 in [protected exact run](https://github.com/ANRGUSC/wasm2lean/actions/runs/50653432345) at `d19b205`, versus Campaign 2 first-touch 58/62. The four identified c_stat discrepancies are closed for these fixtures. |
| WASI developer | 292 preview-1 cases | 292/292 in [protected exact run](https://github.com/ANRGUSC/wasm2lean/actions/runs/50653432345); its OOD set is separately 42/72. On a later [runtime-only replay](evidence/campaign3-ood-wasi-files.json) both direct and indexed models match both references on 50/72. The two references disagree on 13. |
| Rust WASI development / held-out | 408 / 105 | Protected direct: 407/408 and 105/105. [Indexed parallel](https://github.com/ANRGUSC/wasm2lean/actions/runs/50658686194): same counts; `w_alloc_stress/rustc-O0` long timed out at the original 120 s in both runs. [Indexed serial retry](https://github.com/ANRGUSC/wasm2lean/actions/runs/50668849801) achieved 408/408 and 105/105 at the original limit on the earlier revision. The indexed interpreter remains opt-in. |
| Full regression | 31 steps | [31 verified step receipts / 17 successful jobs](evidence/campaign3-protected-regression-receipts.json) from `d19b205` only. [Hosted aggregate verdict passed](https://github.com/ANRGUSC/wasm2lean/actions/runs/50653432345/job/156346209164) and its ZIP digest was independently verified. Receipt success is not 100% of individual scenarios. |
| Loop-containing build pairs | Original 1370 dev / 350 held-out; Rust 1454 dev / 319 held-out (3493 total) | Ten distinct unconditional adequate-fuel comparisons in focused checks (nine AssemblyScript, one Rust), including [six new AS results](evidence/campaign3-recursion-countdown.md). Two more are conditional. The [12-pair automated sweep](evidence/campaign3-as-replay.json) recovered all nine AS proofs and both conditional results. Insertion sort remains open. |
| Rust loop-free observational equivalence | 536 dev / 141 held-out (677 total) | Campaign 2 recorded 299/536 and 82/141. The [targeted float repeat](evidence/campaign3-focused-rust-float.json) closes six earlier state-only comparisons. The complete cohort has yet to be rescored. |
| All Rust equivalence pairs | 2450, including loops | Open; the all-pair set includes the preceding Rust comparisons |
| Rust loop-free per-export properties | 4071 loop-free functions | Two new substantive exact manual contracts plus the separately classified historical audit (333 unconditional kernel no-trap, 1,452 no-exhaustion under historical fuel policy). [A focused structural proof run](evidence/campaign3-rust-call-depth-dev.json) checked 219/219 no-exhaustion bounds for n_assert and n_iter versus 67 previously. [Hosted development shards 0–5](evidence/campaign3-depth-first-six.json) verified 868/1,146 bounds, up from 303. Neither subset implies trap freedom or complete coverage of the 4,071. |
| Third-party clean-run acceptance | Independently maintained Rust/WASI program, proof bound to exact bytes, public instructions and independent replay | [Canonical clean-runner receipt](evidence/campaign3-canonical-clean-runner-receipt.json): reproduced exact bytes, clean CLI smoke, 810/810 reachable function lifts, 17,560 equations, 40,546 audited, changed bytes rejected, and independent Nanoda replay. [Default guest replay](../docs/ADOPTION.md) separates the required startup equalities, byte-copy loop, and cleanup obligations. |

No targets may disappear on retries. An unsupported or legitimately false
claim must be tracked visibly; record proof, conditional proof, refutation,
or unresolved, and report kernel-only replay separately from native-backed
proof. A full benchmark regression pass is not a substitute for the clean
third-party acceptance run. Do not claim this campaign is complete while a
required gate is open.

To audit a complete rerun against the frozen denominators, use
`python3 bench/campaign3_compare.py COHORT NEW_REPORT.json`. It rejects a
missing or extra item and classifies closed, conditional and native-backed
proof claims separately; an absent frame or memory proof is not inferred.

## Integrated development checks

- [Packaged CLI replay](evidence/campaign3-wheel-replay.json) verified one exact Rust lift twice, rejected a change in callee policy on the same bytes, checked the named array contract and derived all eight export fuel bounds. The installed CLI also matched stdin exactly in eleven strict default `cat` executions. This local wheel reused a Lake build cache.
- [Optimized Rust float repeat](evidence/campaign3-focused-rust-float.json) checked `f32_mix` and `rounding` across O1/O3/Os-lto at independently sufficient fuel. The six observations allow independent initial globals. The earlier projection approach below required tied globals. The [hosted repeat](https://github.com/ANRGUSC/wasm2lean/actions/runs/50760962050/job/156640120395) verified all 80 identities and [passed the six-target gate](evidence/campaign3-hosted-rust-float.json). Three other results require stack and memory premises, 11 are unresolved and 60 involve loops outside the probe. The O0 property retry omitted helper f77 after a simplifier limit. All five lifts passed.
- [Scoped default-path replay](evidence/campaign3-default-lean.json) records the individual Lean source hashes and audited namespaces against the original prebuilt library. [Remaining premises](../docs/ADOPTION.md#what-is-still-conditional) prevent an unconditional application claim.

## Earlier development probe outcomes

- **Unoptimized Rust WASI allocator:** [six interleaved trials](evidence/campaign3-local-indexed-wasi.json) on the same pinned Rust 1.97.0 module and the original 120 s limit. Three direct and three indexed runs timed out; Node 24.24.0 and Wasmtime 45.0.0 agreed. The probe does not distinguish which runtime path is faster because neither completed within the limit. This development machine was also running other proof jobs. No change to the frozen result and no promotion of the indexed runner.
- **Rust `s_num`:** [six conditional observation proofs](evidence/campaign3-local-conditional-rust.json) were derived from the accepted whole-state proofs, each still requiring equal corresponding initial globals. All five modules in the repeated slice were certified, and the identities of all ten module pairs and their 80 exports matched the frozen report. Zero of the six improved the original unconditional scope. The artifact's `candidate` is the local Git base; the working tree contained the Campaign 3 proof generator and uses Lean 4.37.1. Hosted runs use committed revisions.
- **Independent replay:** Nanoda accepted the WASI stream and relational loop library showcases (65,385 and 65,243 declarations respectively, including dependencies), without typechecker errors. The checker reported an axiom pretty-printer warning; Lean audits are attached to the showcase declarations. These are library checks, not comparisons on the frozen binaries.

## Loop proof controls and selection

The [loop-pair inventory](campaign3_loop_inventory.py) accounts for every
frozen row. In the original 1,720 pairs, 944 have both sides reported by the
old analyzer as “loop in a function that uses the memory”; only 139 have
both sides in its simple safety-attempted class. This is a structural
prioritization, not a theorem or claim that every such loop accesses memory.

The [byte-level regression](loop-bytes/) reconstructs four independent
Wasm byte sequences. Lean proves equality of the complete execution result
for the memory-writing pair at every common fuel value (including matched
trap state). On the scalar pair it also proves equal normal results at
independently sufficient fuel. These manual controls do not promote frozen
benchmark scores or establish automated invariant generation.

The subsequent linear signature-cache repeat used the same original case and
120 s per trial. [All six trials timed out](evidence/campaign3-local-signature-cache-wasi.json),
including all three indexed runs. The default has not changed. The native
profile of a shorter non-frozen run found repeated type lookups but also
allocation/reference-count and instruction dispatch costs, which a signature
cache alone cannot remove.

Nanoda accepted the exact scalar fixture proof and dependencies (189,965
declarations, zero typechecker errors; one axiom pretty-printer warning).
The Lean audit separately lists only standard axioms. Independent replay of
the actual frozen `fillInc` proof has its own evidence step.

The Rust development `n_iter` control also proves full-result equivalence of
the O1/O3 `sum_even` exports at common fuel, across reordered locals and both
the unrolled and remainder loops. It does **not** yet establish independent
sufficient fuel, so the stronger frozen pair count is unchanged. The same
reproducer checks binding of the loop-free O3 `any_all` theorem to the exact
binary and its complete bit-count and two flag specification.

Both independent sufficient-fuel **AssemblyScript** proofs were accepted by
[Nanoda](evidence/campaign3-frozen-nanoda.json), with 190,024 and 190,028
declarations including dependencies and zero typechecker errors. The tool
noted an axiom pretty-printer warning; both Lean modules audit to the standard
axioms only.

### Full regression and automatic lockstep checkpoint

- [Full 31-step regression](https://github.com/ANRGUSC/wasm2lean/actions/runs/50653432345) started at `d19b205`. It spans all 17 groups, preserves artifact identities, and won’t be canceled by an ordinary later push. The final receipts for this run are now linked in the table above.
- The lockstep generator now rediscovered both existing exact AssemblyScript memory-loop comparisons, including the counter/accumulator swap for `sum`. A fresh replay passed all four exact checked lifts, both newly synthesized whole-result shared-fuel theorems, and the two earlier manual independent-fuel theorems. The deliberately changed store control still lifted, but the generator did not issue a certificate. These are the same two frozen pairs as before, not two additional pairs or independent-fuel automation.
- The ready scheduler is opt-in and changes no generated Lean source. Both schedulers generated identical sources and accepted the same 71 functions and 1,609 audited theorems for the exact Rust `s_num/rustc-O1` control (49.7 s layers, 54.1 s ready, one sequential comparison; no speedup claim). It records individual files and partial completion. An exact-byte `uutils` run with the ready scheduler was started separately; no completed acceptance claim.
- Independent Nanoda replay locally accepted both exact Rust proof targets (`AnyAllFull`: 190,011 declarations; `EvenPair`: 190,250), with zero typechecker errors and the known pretty-printer warning. This does not change their guarantee scope.

### Stable fuel, and a second substantive Rust contract

- `Wasm2Lean.Fuel.invoke_stable` proves that every result other than `.oof` stays the same when the bound increases, including trap/exit stores and host history. This is a theorem of the exact reference interpreter, not an assumption or an inference of termination. Its two reusable corollaries relate independent fuel values when they both complete, or when a common certified bound suffices.
- `EvenPair.independent_sufficient` now closes a previously open **frozen Rust pair** at stronger independent adequate fuel: exact O1 and O3 `n_iter.sum_even` results match whenever each integer fuel budget is at least `1 + max(n / 4, n % 4)` for unsigned input `n`. The O3 proof ranks the compiler's main loop and remainder exactly; the general lemma and prior shared-fuel theorem carry the result to the O1 build. Both sides are separately proved not to exhaust fuel above this bound. This brings distinct manually proved sufficient-fuel pairs to **3 of 3,493** on the recorded cohort, with the other targets still open; it does not increase the number of automatically proved pairs. The earlier weaker description of this pair as shared-fuel only is historical.
- The distinct Rust loop-free `n_assert/rustc-O3,array_from` function has a kernel-checked exact behavior contract at all positive fuel: return the specified big-endian word if four bytes are readable and the length is four; trap with the original store if the length is four and the address does not fit; otherwise return `0x09090909` without reading memory. The exact source-controlled module is pinned by SHA-256 `9775801964c01038ef8f046fc3822aead992923489aa25b7ecd86c577e4bb76f`. This makes two manually added substantive Rust loop-free functional contracts, not an improvement claim about the general no-trap automation.
- The repeatable audit `bench/campaign3_rust_obligations.py` separates previously reported Rust proofs from premises, residual formulas, and unavailable evidence across all 4,071 frozen functions. There are 333 unconditional kernel no-trap verdicts and 1,452 unconditional kernel no-exhaustion/termination verdicts under the historical report's stated fuel definition. Residual formulas are not counted as proofs of universal no-trap, and no held-out percentage was changed.
- The [focused five-job WASI run](https://github.com/ANRGUSC/wasm2lean/actions/runs/50645400959) at `c26893e` completed: dev **292/292**, held-out **62/62**, OOD **40/72** (historical floor), Rust development **407/408** (historical floor), Rust held-out **105/105**. A green job does not turn an explicit historical floor into full coverage. The complete 31-step run remains a distinct evidence source.
- The 3-worker local `uutils` attempt was interrupted by the investigator after sustained machine pressure (under ~1.2 GiB available RAM, no swap, heavy input I/O). At interruption 29 of 71 generated Lean files had objects, including the exact decode/module checkpoint, no integrated audit or guest theorem. This is neither a completed timing comparison nor a proof failure. The separate hosted exact-revision runs were not interrupted by that action.

### Reusable ranked automation and capped hosted WASI comparison

- The signed unit-counter recipe now automatically generates exact whole-result independent adequate-fuel proofs for `fillInc`, `sum`, and `isSorted` (including early return after multiple memory reads), without supplying an operand mapping by hand. A complete 12-pair pre-existing non-held-out AssemblyScript slice yielded **3 unconditional adequate-fuel proofs, 1 conditional adequate-fuel proof, and 8 unresolved**. All ten input modules lifted with clean kernel audits, and every case identity is in `bench/evidence/campaign3-as-ranked-sweep.json`. The conditional `fact` proof explicitly requires a signed limit below INT_MAX; the exact O0 artifact at that excluded input exhausts every finite budget. Counting the three AS pairs and the separate manual Rust `sum_even` pair gives four distinct strong exact comparisons so far, not general coverage of the 3,493 targets.
- The independently checked hosted Rust job [156309807893](https://github.com/ANRGUSC/wasm2lean/actions/runs/50656601733/job/156309807893) accepted the exact stronger `EvenCompleted` proof (190,322 declarations), `AnyAllFull` (190,038), and `ArrayProof` (190,040). Fresh local independent replay also accepted the stronger Rust loop and endian contract; logs are in `bench/evidence/campaign3-rust-strong-nanoda.json`.
- Downloaded the [hosted allocation comparison](https://github.com/ANRGUSC/wasm2lean/actions/runs/50656601733/job/156309807916) for the exact frozen `w_alloc_stress/rustc-O0` long case at unchanged 120 s. All six trials returned zero and agreed with Node and Wasmtime. Median direct **103.303 s** vs indexed **76.061 s** (26.4% less wall time on that runner). This reproduces the formerly timing-out case on this runner, not a blanket speedup or full-matrix result; previous local runs still timed out, and the historical default Rust-WASI development score remains 407/408 pending rerun.
- A separate, durable indexed-model workflow checks exactly the existing 408 development and 105 held-out Rust-WASI case identities and kernel gates. It does not replace the protected default-runner regression or change the product default. A green result is claimed only if every indexed case and certificate passes.

### Exact canonical guest: remaining certification boundaries

The independent clean-run result is a lifting/rebuild milestone, not a proof
that the entire guest satisfies the proposed observable property. The exact
one-loop drain proof preserves bytes through WASI read/full-write and was
independently replayed for the generalized live buffer capacity. Startup
now composes the actual typed main/Once-cell call and the guest's initial
args_sizes_get write/read, but no closed theorem yet establishes all f17 loop
premises from the canonical argv/environment/descriptor state. Empty runtime
flush is checked; allocator success and actual cleanup are still separate
obligations. See [main arguments](evidence/campaign3-canonical-main-arguments.md),
[guest thunk entry](evidence/campaign3-canonical-argv-thunk-entry.md), and
[flush and independent drain replay](evidence/campaign3-canonical-empty-flush-and-live-drain.md).

### Wider automatic search and unsigned ranking

The [exact nine-live-operand control](loop-wide/) now checks both common- and independently adequate-fuel guarantees, with a separate concrete negative witness. All seven exact O1/O3 looping comparisons for frozen Rust development `n_iter` were audited; this generator did not close any new frozen pair. [Exact rejection/attempt inventory](evidence/campaign3-wide-loop-frozen-rust-probe.json).
