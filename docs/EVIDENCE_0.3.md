# Evidence for 0.3.0

One row for each claim in the [README](../README.md) and the [release notes](../CHANGELOG.md).
The rows name the revision each result was obtained at. **No run named on this page is at the release commit.** The results of the rows
marked ↻ were last obtained at `020ef67`, the last full run before the release commit, unless the row names another revision. They are
obtained again at the release commit, and those results are attached to the release: writing them here
would change the commit ([what ran where](#at-the-release-commit)).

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
| An accepted certificate of two builds with loops: if both runs finish, their results agree (class S2) | Kernel; some rows Conditional | `Cert.finished` in [Sim/Check.lean](../lean/Wasm2Lean/Sim/Check.lean) | Lean; AI-reviewed in [#24](https://github.com/ANRGUSC/wasm2lean/pull/24) and [#29](https://github.com/ANRGUSC/wasm2lean/pull/29) |
| The same outside the stack frames (S3), or unless the debug build does not return (S4) | Conditional: premises about which accesses touch the frames | `FCert.finished` in [Sim/Frames.lean](../lean/Wasm2Lean/Sim/Frames.lean), `TCert.finished` in [Sim/Stack.lean](../lean/Wasm2Lean/Sim/Stack.lean) | Lean; AI-reviewed in [#26](https://github.com/ANRGUSC/wasm2lean/pull/26) and [#29](https://github.com/ANRGUSC/wasm2lean/pull/29) |
| Above a certified call depth, fuel cannot run out | Kernel; with `--managed-table` Conditional | `CallDepth.Bound.sufficient`, `CallDepth.ManagedBound.sufficient` in [CallDepth.lean](../lean/Wasm2Lean/CallDepth.lean) | Lean |

**The definitions behind the `cat` theorem.** A second AI agent, which wrote none of them, read the definitions of decoding, instruction
execution, memory, integer and float arithmetic, constant expressions and the initial state line by line against the WebAssembly core specification, at
`6f4854b`; vectors, which this `cat` binary does not use, only in part. It found no instruction with a wrong result, trap condition or operand order.
The reference definition `invoke`, compiled, agreed with V8 on 29,077 of 29,077 edge-case calls. It found gaps in how a module
is started and in the treatment of invalid modules. None affects this binary, and they are [listed](UNSUPPORTED.md#execution).
Not read: the proofs, and `Validate.lean` and `Direct.lean`, which this theorem does not refer to. This is a reading with tests, not a proof of equivalence with the specification.

lean-certify: 696 theorems at `020ef67`, [run 51942128059](https://github.com/ANRGUSC/wasm2lean/actions/runs/51942128059). ↻ It does not cover the files under `Sim/`.

## Theorems about particular files

| Claim | Kind | Theorem or command | Revision and run | Checked by |
|---|---|---|---|---|
| uutils `cat` without arguments copies every finite input to standard output and returns normally | Kernel; model of WASI, one binary | `CatCanonicalCat.io`, [statement](../bench/adopt-cat/final-cat.lean.in), [assumptions](ADOPTION.md) | kernel `b503ff8`, [run 51868850288](https://github.com/ANRGUSC/wasm2lean/actions/runs/51868850288), job `locale-kernel` (the run is red overall because of its first shard jobs; this job is the evidence); shards `e9f106b`, [run 51891523726](https://github.com/ANRGUSC/wasm2lean/actions/runs/51891523726) ↻ | Lean; Nanoda, 332,336 declarations in 787 shards; AI-reviewed in [#23](https://github.com/ANRGUSC/wasm2lean/pull/23) |
| The compiled `gcd` computes the greatest common divisor | Kernel | `gcd_correct` in [Gcd.lean](../lean/Showcase/Gcd.lean) | builds with the showcase | Lean |
| clang's vectorised sum computes the sum, for every length, of an array inside the memory | Kernel | `sum_correct` in [VectorSum.lean](../lean/Showcase/VectorSum.lean) | `lake build Showcase.VectorSum` | Lean |
| `sat_add` saturates; `midpoint` lies between its arguments | Kernel, and the second also Native | [Properties.lean](tutorial/Properties.lean) | every push, `docs/tutorial/run.sh` | Lean; Nanoda on the module at `020ef67`, [run 51942132626](https://github.com/ANRGUSC/wasm2lean/actions/runs/51942132626) ↻ |
| The bundled example returns 42 from a clean installation | Kernel | `Answer.returns42` | every push that touches the package, workflow *Distribution and installed proof* ↻ | Lean |
| Fuel bounds for 3,377 of 4,071 frozen Rust functions | Kernel | `fN.depth` | `1684768`, [run 50831351134](https://github.com/ANRGUSC/wasm2lean/actions/runs/50831351134); again `020ef67`, [run 51942130444](https://github.com/ANRGUSC/wasm2lean/actions/runs/51942130444) ↻ | Lean |
| Fuel bounds for the other 694 | Conditional | `fN.managedDepth`; hypothesis `CallDepth.ManagedTable host` | `ae4c210`, [run 50832934632](https://github.com/ANRGUSC/wasm2lean/actions/runs/50832934632); again `020ef67`, [run 51942130444](https://github.com/ANRGUSC/wasm2lean/actions/runs/51942130444) ↻ | Lean |
| 333 of those 4,071 functions never trap | Kernel | `fN.trapsx` | [baseline report](../bench/evidence/campaign3-rust-baseline-obligations.json) | Lean |
| 30 development pairs with loops agree at equal fuel, 17 of them above independent bounds | Kernel; 2 more Conditional | [identities and scopes](../bench/loop-frozen/README.md#campaign-4-coverage) | [receipts](../bench/evidence/campaign4-loop-nanoda.json); again `020ef67`, [run 51942134317](https://github.com/ANRGUSC/wasm2lean/actions/runs/51942134317) ↻ | Lean; Nanoda |
| Two builds with loops, if both runs finish (S2): <!-- c8:dev:looping -->620 / 2,824 development, <!-- c8:heldout:looping -->159 / 669 old held-out, <!-- c8:holdout8:looping -->109 / 1,085 new held-out pairs | Kernel for <!-- c8:dev:looping:no assumption -->564 / 2,824, <!-- c8:heldout:looping:no assumption -->146 / 669 and <!-- c8:holdout8:looping:no assumption -->99 / 1,085 of them; the others Conditional (initial globals, or the module's own table) | `agree`, one theorem for each pair, [Campaign 8](../bench/CAMPAIGN8.md) | development `f93e9da`, [run 51944525407](https://github.com/ANRGUSC/wasm2lean/actions/runs/51944525407); held-out `8ec386d`, [run 51953870862](https://github.com/ANRGUSC/wasm2lean/actions/runs/51953870862) and [run 51953874301](https://github.com/ANRGUSC/wasm2lean/actions/runs/51953874301) | Lean |
| The same outside the stack frames (S3): <!-- c8:dev:looping:S3 -->349 / 2,824, <!-- c8:heldout:looping:S3 -->85 / 669, <!-- c8:holdout8:looping:S3 -->26 / 1,085 more pairs | Conditional: `Apart` or `Separate`, and `StackRoom` with matched calls | as above | as above | Lean; the premises tested on concrete runs |
| S2 or S3 unless the debug build does not return (S4): <!-- c8:dev:looping:S4 -->44 / 2,824, <!-- c8:heldout:looping:S4 -->28 / 669, <!-- c8:holdout8:looping:S4 -->13 / 1,085 more pairs. Not an equivalence | Conditional, as for S3 | as above | as above | Lean; the premises tested on concrete runs |
| Loop-free Rust pairs with the same three statements, apart: <!-- c8:dev:loop-free -->220 / 536, <!-- c8:dev:loop-free:S3 -->61 / 536, <!-- c8:dev:loop-free:S4 -->60 / 536 development; <!-- c8:heldout:loop-free -->44 / 141, <!-- c8:heldout:loop-free:S3 -->19 / 141, <!-- c8:heldout:loop-free:S4 -->12 / 141 held-out | S2 Kernel, <!-- c8:dev:loop-free:no assumption -->215 / 536 and <!-- c8:heldout:loop-free:no assumption -->43 / 141 without any assumption; S3 and S4 Conditional | as above | as above | Lean |

## Measurements

An item passes when it is lifted completely, its certificates are accepted with the standard axioms, and the semantics agrees
with the reference runtimes on its test cases. The first two parts are kernel results, the third is a test. *First touch* is the first
evaluation of a set that was frozen before. ↻ applies to all rows but the last two
and the generated large modules held out.
The latest numbers are from [run 51924595953](https://github.com/ANRGUSC/wasm2lean/actions/runs/51924595953) of all 39 steps at `020ef67`. Every step passed. A step passes when it
reaches its recorded count, so an item that was open before does not turn it red: the table has those items.

| Set | Development | Held-out, first touch | Held-out, latest | Step of `bench/regress.py` |
|---|---:|---:|---:|---|
| Original corpus | 1,133 / 1,133 | 228 / 228 | 228 / 228 | `dev`, `heldout` |
| Floating point | 1,049 / 1,049 | 266 / 266 | 266 / 266 | `floats-dev`, `floats-heldout` |
| SIMD | 356 / 356 | 97 / 97 | 97 / 97 | `simd-dev`, `simd-heldout` |
| WASI | 292 / 292 | **58 / 62** | 62 / 62 | `wasi-dev`, `wasi-heldout` |
| Linked programs | 258 / 261 (Campaign 2: 253) | 73 / 73 | 73 / 73 | `multi-dev`, `multi-heldout` |
| Rust | 995 / 995 | 230 / 230 | 230 / 230 | `rust-dev`, `rust-heldout` |
| Rust with WASI | 407 / 408; the other case comes close to its time limit and passed in a run at `6c6ec04` | 105 / 105 | 105 / 105 | `rustwasi-dev`, `rustwasi-heldout` |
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

**Before the release commit.** The commit that carries this page cannot name its own runs. These are the last runs before it. All are green but the first `cat` run:

| Workflow | Commit | Run |
|---|---|---|
| Full regression, 39 of 39 steps | `020ef67` | [run 51924595953](https://github.com/ANRGUSC/wasm2lean/actions/runs/51924595953) |
| lean-certify | `020ef67` | [run 51942128059](https://github.com/ANRGUSC/wasm2lean/actions/runs/51942128059) |
| Campaign 4 Rust conditional table bounds | `020ef67` | [run 51942130444](https://github.com/ANRGUSC/wasm2lean/actions/runs/51942130444) |
| Independent type checking | `020ef67` | [run 51942132626](https://github.com/ANRGUSC/wasm2lean/actions/runs/51942132626) |
| Campaign 3 research probes | `020ef67` | [run 51942134317](https://github.com/ANRGUSC/wasm2lean/actions/runs/51942134317) |
| The `cat` replay: kernel job `locale-kernel` | `b503ff8` | [run 51868850288](https://github.com/ANRGUSC/wasm2lean/actions/runs/51868850288), red overall because of its first shard jobs. The job `locale-kernel` is green and is the evidence |
| The `cat` replay: Nanoda, all shards | `e9f106b` | [run 51891523726](https://github.com/ANRGUSC/wasm2lean/actions/runs/51891523726) |

Between `020ef67` and the release commit, no file under `lean/` or `wasm2lean/` changed except the loop checker in `lean/Wasm2Lean/Sim/` and the version number.
The sweeps of the loop checker were made at `f93e9da` (development) and `8ec386d` (held-out). The held-out sweeps are not repeated.

**At the release commit.** The workflows of the first table run there before the tag is set. Their results are attached to the release,
because adding them here would change the commit. If the release has no such attachment, this page
is not evidence for the released commit, only for the commits it names.
