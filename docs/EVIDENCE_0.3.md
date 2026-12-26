# Evidence for 0.3.0

One row for each claim in the [README](../README.md) and the [release notes](../CHANGELOG.md).
**Draft.** The rows name the revision each result was last obtained at. Before the release, the rows marked ↻ are
obtained again at the release commit ([how](#at-the-release-commit)).

**Kind.** *Kernel*: a theorem that Lean's kernel accepts with `propext`, `Classical.choice` and `Quot.sound` only, and no
open condition besides those the row states. *Conditional*: the same, with hypotheses that somebody has to discharge.
*Native*: the proof also trusts compiled evaluation (`bv_decide`). *Test*: runs that were compared; it proves nothing beyond them.

**Checked by.** *Lean*: the kernel of 4.37.1. *Nanoda*: the independent Rust checker, on the export of the same proof.
*lean-certify*: the checkers doppio, con-leche and leap, over the listed library modules. *AI-reviewed*: a separate AI agent
that did not write the change read it and left a report on the pull request. **No row has been reviewed by a person
outside the project.**

## Theorems of the library

| Claim | Kind | Theorem | Checked by |
|---|---|---|---|
| The interpreter that runs programs equals the reference definition | Kernel | `Wasm2Lean.invoke_eq` in [Direct.lean](../lean/Wasm2Lean/Direct.lean) | Lean; lean-certify |
| A valid module never reaches `invalid`, for a host with typed answers | Kernel, host hypothesis | `validate_sound`; without imports `validate_sound_fresh` needs none, in [Soundness.lean](../lean/Wasm2Lean/Soundness.lean) | Lean; lean-certify |
| The same for linked programs | Kernel, typed outside | `Link.instantiate_sound`, `Link.call_sound` in [SoundnessLink.lean](../lean/Wasm2Lean/SoundnessLink.lean) | Lean; lean-certify |
| The same for WASI programs, on both models | Kernel | `Wasi.wasi_sound`, `WasiFull.wasi_sound` | Lean; lean-certify; AI-reviewed in [#25](https://github.com/ANRGUSC/wasm2lean/pull/25) |
| The large WASI model runs programs of the small one identically when its extras are off | Kernel | `WasiFull.invoke_base` in [HostMap.lean](../lean/Wasm2Lean/HostMap.lean) | Lean; lean-certify; AI-reviewed in #25 |
| What a WASI call may change, for a return, a trap and an exit | Kernel | `Wasi.hcall_contract`, `WasiFull.hcall_contract` | Lean; lean-certify; AI-reviewed in #25 |
| Frame contracts are sound for returns, traps and exits | Kernel | `Frame.sound` in [Frame.lean](../lean/Wasm2Lean/Frame.lean) | Lean; lean-certify |
| Above a certified call depth, fuel cannot run out | Kernel; with `--managed-table` Conditional | `CallDepth.Bound.sufficient`, `CallDepth.ManagedBound.sufficient` in [CallDepth.lean](../lean/Wasm2Lean/CallDepth.lean) | Lean |

lean-certify: 696 theorems at `2a7dfc8`, [run 51878144312](https://github.com/ANRGUSC/wasm2lean/actions/runs/51878144312). ↻

## Theorems about particular files

| Claim | Kind | Theorem or command | Revision and run | Checked by |
|---|---|---|---|---|
| uutils `cat` without arguments copies every finite input to standard output and returns normally | Kernel; model of WASI, one binary | `CatCanonicalCat.io`, [statement](../bench/adopt-cat/final-cat.lean.in), [assumptions](ADOPTION.md) | kernel `b503ff8`, [run 51868850288](https://github.com/ANRGUSC/wasm2lean/actions/runs/51868850288), job `locale-kernel`; shards `e9f106b`, [run 51891523726](https://github.com/ANRGUSC/wasm2lean/actions/runs/51891523726) ↻ | Lean; Nanoda, 332,336 declarations in 787 shards; AI-reviewed in [#23](https://github.com/ANRGUSC/wasm2lean/pull/23) |
| The compiled `gcd` computes the greatest common divisor | Kernel | `gcd_correct` in [Gcd.lean](../lean/Showcase/Gcd.lean) | builds with the showcase | Lean |
| clang's vectorised sum computes the sum, for every length, of an array inside the memory | Kernel | `sum_correct` in [VectorSum.lean](../lean/Showcase/VectorSum.lean) | `lake build Showcase.VectorSum` | Lean |
| `sat_add` saturates; `midpoint` lies between its arguments | Kernel, and the second also Native | [Properties.lean](tutorial/Properties.lean) | every push, `docs/tutorial/run.sh` | Lean; Nanoda on the module, [run 50579155360](https://github.com/ANRGUSC/wasm2lean/actions/runs/50579155360) ↻ |
| The bundled example returns 42 from a clean installation | Kernel | `Answer.returns42` | every push that touches the package, workflow *Distribution and installed proof* ↻ | Lean |
| Fuel bounds for 3,377 of 4,071 frozen Rust functions | Kernel | `fN.depth` | `1684768`, [run 50831351134](https://github.com/ANRGUSC/wasm2lean/actions/runs/50831351134) ↻ | Lean |
| Fuel bounds for the other 694 | Conditional | `fN.managedDepth`; hypothesis `CallDepth.ManagedTable host` | `ae4c210`, [run 50832934632](https://github.com/ANRGUSC/wasm2lean/actions/runs/50832934632) ↻ | Lean |
| 333 of those 4,071 functions never trap | Kernel | `fN.trapsx` | [baseline report](../bench/evidence/campaign3-rust-baseline-obligations.json) | Lean |
| 30 development pairs with loops agree at equal fuel, 17 of them above independent bounds | Kernel; 2 more Conditional | [identities and scopes](../bench/loop-frozen/README.md#campaign-4-coverage) | [receipts](../bench/evidence/campaign4-loop-nanoda.json) ↻ | Lean; Nanoda |

## Measurements

An item passes when it is lifted completely, its certificates are accepted with the standard axioms, and the semantics agrees
with the reference runtimes on its test cases. The first two parts are kernel results, the third is a test. *First touch* is the first
evaluation of a set that was frozen before. ↻ applies to all rows but the last two.
The development numbers of SIMD, WASI, linked programs, Rust and Rust with WASI are from
[run 51901224467](https://github.com/ANRGUSC/wasm2lean/actions/runs/51901224467) at `6c6ec04`, a rehearsal of the release run. That run
ended red on `fuzz-link` alone, whose expected count was still the old 3,942; the other 38 of 39 steps passed.

| Set | Development | Held-out, first touch | Held-out, latest | Step of `bench/regress.py` |
|---|---:|---:|---:|---|
| Original corpus | 1,133 / 1,133 | 228 / 228 | 228 / 228 | `dev`, `heldout` |
| Floating point | 1,049 / 1,049 | 266 / 266 | 266 / 266 | `floats-dev`, `floats-heldout` |
| SIMD | 356 / 356 | 97 / 97 | 97 / 97 | `simd-dev`, `simd-heldout` |
| WASI | 292 / 292 | **58 / 62** | 62 / 62 | `wasi-dev`, `wasi-heldout` |
| Linked programs | 258 / 261 (Campaign 2: 253) | 73 / 73 | 73 / 73 | `multi-dev`, `multi-heldout` |
| Rust | 995 / 995 | 230 / 230 | 230 / 230 | `rust-dev`, `rust-heldout` |
| Rust with WASI | 408 / 408 (Campaign 2: 407; one case comes close to its time limit) | 105 / 105 | 105 / 105 | `rustwasi-dev`, `rustwasi-heldout` |
| Generated large modules | 15,586 / 15,586 | 3,359 / 3,359 | not repeated | `large-dev` |
| Loop-free pairs of builds | 1,018 / 1,060 | **126 / 141**, target 95% missed | 126 / 141 | `props-dev`, `props-heldout` |
| Random linked programs | 4,027 / 4,029; on the other two Node and wasmtime disagree about NaN bits | | | `fuzz-link` |
| Loop-free pairs of Rust builds | 299 / 536 | 82 / 141 | not repeated | workflow *Rust properties* |
| Third-party modules, certified functions | | 13,537 / 13,548 in nine modules; later 948 / 948 in three with SIMD and 3,020 / 3,020 in two with table instructions | rollup 2,010 / 2,010 | workflow *Large module checks*, [Campaign 6](../bench/CAMPAIGN6.md) |

Pairs: 732 of the 1,018 are Kernel, 286 Native, and all may carry hypotheses on the stack pointer (24 also on a data segment).
Of the 677 Rust pairs 164 are Kernel without any extra hypothesis ([coverage](RUST_COVERAGE.md)).

## Tests of fidelity

| Claim | Command | Last result |
|---|---|---|
| The semantics passes the official core suite, except for the features it does not cover | steps `spec`, `spec-cps`, `spec-link`, `spec-link-cps` | 54,198 and 59,668 of 65,529 pass, 0 fail ↻ |
| Each SIMD instruction agrees with V8 and wasmtime on random operands | `simd-ops` | 372 exports, 0 disagreements ↻ |
| Table instructions agree on random programs | `table-ops` | 32,000 steps, 0 disagreements ↻ |
| The validator agrees with `wasm-tools` | `validate-fuzz` | 20,000 mutants, 0 disagreements ↻ |
| Stores survive traps and exits, as in the runtimes | `trap-store`, `trap-mutants` | 165 steps agree; 16 of 16 wrong semantics caught ↻ |
| The WASI model agrees with Node and wasmtime where they agree | `wasi-suite`, `wasi-fuzz` | 59 of 72, all on which the two runtimes agree; 12,000 calls, 0 differences. 71 of 72 meet the test's own expectation ↻ |
| Tampered certificates and claims are refused | `controls` | all as expected ↻ |
| What has no semantics is refused or reported | `python3 bench/test_unsupported.py` | 24 of 24 cases ↻ |
| The documents can be followed as written | `docs/tutorial/run.sh`, `bench/test_docs.py docs/CERTIFICATE_REPLAY.md` | pass ↻ |
| The wheel and the source distribution can be rebuilt byte for byte | `tools/build_release.py` | [record](../bench/evidence/campaign4-distribution.json) ↻ |

## At the release commit

| What | How |
|---|---|
| Fast subset, package, clean installation | every push: workflows *ci* and *Distribution and installed proof* |
| All steps of `bench/regress.py`, and one verdict over them | workflow *Full regression* |
| Library, by three more checkers | workflow *lean-certify* |
| Fuel bounds, both kinds | workflow *Campaign 4 Rust conditional table bounds* |
| Loop proofs and functional Rust proofs, with Nanoda | workflow *Campaign 3 research probes* |
| Tutorial and a 1.28 MB module, with Nanoda | workflow *Independent type checking* |
| The `cat` theorem and the production preflight | workflow *Campaign 3 canonical uutils full replay* with `release` ([RELEASE.md](RELEASE.md#production-preflight)) |

Results at the release commit: none yet.
