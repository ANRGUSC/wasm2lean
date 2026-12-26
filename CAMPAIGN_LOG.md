# Campaign 2 log

Working notes for the second wasm2lean campaign: plan, decisions, dead ends and the
status of each workstream. It is written so that the work can be resumed in a new
session by reading this file and `git log`. Newest status is at the top of each section.

Baseline: commit `b173ad4` (campaign 1). Campaign brief: see the pull request
descriptions; the axis table is repeated in `bench/RESULTS.md`.

## Whole-program proof of `cat` (2026-12-26)

`CatCanonicalCat.io` (default `cat` of uutils coreutils, exact binary `316191156f08…`, modeled WASI
host, every finite stdin, budget at least `max 97 (⌈n / 65536⌉ + 6)`) has a kernel proof and a complete
independent replay. Kernel at `b503ff8`, run 51868850288; Nanoda at `e9f106b`, run 51891523726: 332,336
declarations in 787 shards, none unchecked, only the three standard axioms.
Receipt: `bench/evidence/campaign8-cat-whole-guest.json`. Statement, assumptions and the
argument for the shards: `docs/ADOPTION.md`.

- Dead end: one Nanoda process for the 1.6 GB export. It hit GitHub's six-hour limit and ran out of memory.
- Not the size but a few theorems with an untraced `bif true` step took over 14 GB. Their proofs now
  name the rule; no statement changed.
- Dead end: a cut that left a range unchanged when its last declaration held most of the size.
  One tuning job repeated the same shard for four hours. Every cut now makes smaller ranges, with a test.
- con-leche on the full export gave no verdict (the runner shut down) and was dropped. Nanoda is the only independent checker of the whole proof.
- The pins `REVIEWED_CAT_SOURCE` and `REVIEWED_DEFINITIONS` in `tools/check_release.py` are set after a review by a
  separate AI agent (pull request #23).
- Open: the replay at the release commit, and a review of the statement by a person outside the project.

## Campaign 8, held-out runs, and the 0.3.0 candidate (2026-12-26)

Each held-out set ran once, at merge commit `8ec386d`: the old split in run 51953870862, the new set in run 51953874301. No job failed and none
was repeated. Tables and marks: `bench/CAMPAIGN8.md`.

- Old split, a repeated measurement: 159 S2, 85 S3 and 28 S4 of 669 looping pairs. Its three marks (20%, 30%, 35%) were met.
- New set, first run: 109 S2, 26 S3 and 13 S4 of 1,085. Its three marks (15%, 25%, 30%) were missed, by 54, 137 and 178 pairs.
- Lesson: rules added while looking at development rows did not carry over to musl and to published crates. The commonest
  obstacle there is a recursive call in one build against a loop in the other (337 rows). The new set has been seen now, so the next round needs another one.
- The ledger `docs/EVIDENCE_0.3.md` names the last runs before the release commit. The results at that commit are attached to the
  release, because adding them would change the commit.
- The full regression at `020ef67` (run 51924595953) passed 39 of 39 steps. In it `rustwasi-dev` has 407 of 408: the case near its time limit missed it again.

## Status per workstream

| | Workstream | Branch | State |
|---|---|---|---|
| A | Conformance (spec suite, CPS = direct style) | `campaign2/A-conformance` | merged (pull request 2). Validator for `assert_invalid` deferred (see Decisions) |
| C | Scale (modular checking, byte-range decode certificate, parallel files, 1 MB) | `campaign2/C-scale` | [PR #3](https://github.com/ANRGUSC/wasm2lean/pull/3) merged. The follow-up in I certifies all 18,945 generated exports and 13,537 / 13,548 third-party functions. See the scaling figure in section C. |
| D | Memory (lemma library, frame contracts, stack-free summaries, typed views) | `campaign2/D-memory` | merged (pull request 4). Not done: summaries for loops, recursion, indirect calls, calls to imports; separation for addresses that depend on loaded values; `memory.copy`/`fill` rules in the summary simp set |
| B | Floats (all f32/f64 instructions, conversions, NaN choice) | `campaign2/B-floats` | merged (pull request 5). Not done: nothing is proved about NaN payloads beyond what the oracle model says; the 4 `v128` functions and the externref table instructions stay without semantics |
| F | Host and WASI preview 1 | `campaign2/F-wasi` | merged (pull request 7), with main's trap-state fix merged and extended (issue #6). Regression `c2-F2`: 18 steps, official suite 27,177 / 0 in both interpreters, WASI dev 292 / 292, held-out first touch 58 / 62, official WASI test suite first touch 72 / 72 certified and 40 / 72 agreeing. See "Workstream F" below for what is not done |
| G | Several modules (linking) | `campaign2/G-linking` (on top of F) | merged (pull request 8). Linking semantics, link certificates, multi-module track (held-out first touch 73 / 73, dev 253 / 261), official suite on the linking semantics 27,590 / 0, trap state across instances corrected for issue #6 with 13 of 13 mutants killed. See "Workstream G" below for what is not done |
| E | Push-button properties | `campaign2/E-properties` | pull request 9 open. Dev: frame contract 1,250 / 1,251, exact trap condition and termination bound for 621 / 621 attempted loop-free functions (623 eligible by loop status), 1,018 / 1,060 loop-free build pairs proved equivalent (96.0%; 994 without a data-segment hypothesis), 761 also on the whole state. Held-out first touch: frame contract 235 / 235, 85 / 85 loop-free functions, 126 / 141 build pairs (89.4%, below the target; the 15 open pairs are the `wasm-opt` build with a fixed frame that a pointer argument can alias). See "Workstream E" below for what is not done |
| H | Rust (`wasm32-unknown-unknown`, `wasm32-wasip1`, allocator and panic paths) | `campaign2/H-rust` (on top of E) | [PR #10](https://github.com/ANRGUSC/wasm2lean/pull/10). `rust` track dev 995 / 995, held-out first touch 230 / 230; `rustwasi` dev 407 / 408 (one run limit), held-out first touch 105 / 105; 11 third-party Rust binaries 3,205 / 3,205 functions certified. Push-button properties on the Rust track: see "Workstream H" below |
| I | Use (CLI, tutorial, CI) | `campaign2/I-use` (on top of H) | Stable CLI, tutorial tested in CI, independent replay through 1.28 MB and the C follow-up. The full regression uses 31 steps after merging H. |

Order: A, then C and D, then B, F, G, then E, H, I. Branches are stacked (each one
starts from the previous one) and each has its own pull request.

## Machine and toolchain (2026-12-18)

4 cores, 15 GB RAM, Ubuntu 24.04, no GPU. Network is restricted to package registries
and GitHub.

| Tool | Version | How it was obtained |
|---|---|---|
| Lean | 4.37.1 | GitHub release tarball, linked into elan (`release.lean-lang.org` is not reachable) |
| clang / wasm-ld | 18.1.3 (Ubuntu) | preinstalled |
| zig | 0.14.1 | `pip install ziglang==0.14.1` (the corpus uses `@splat` on arrays, so 0.14 or later) |
| node | 22.23.5 (V8) | preinstalled |
| binaryen, wabt, assemblyscript | `tools/package-lock.json` | `npm install` in `tools/` |
| rustc / cargo | 1.97.0, targets `wasm32-unknown-unknown`, `wasm32-wasip1` | `rustup target add` (worked) |
| wasmtime | 45.0.0 | GitHub release |
| wasi-sdk | 29.0 (clang 21.1.4) | GitHub release |
| wabt binaries | 1.0.37 | GitHub release |
| wasm-tools | latest on crates.io | `cargo install wasm-tools --locked` |
| spec test suite | `WebAssembly/spec` commit `281d7a7` (2026-12-17) | `git clone --depth 1` |

`bench/run.py` finds Lean through `LEAN_BIN`; set it to `$(dirname $(elan which lean))`.

## Plan

### Trusted definitions: staged redesign ("semantics v2")

Every later workstream needs the trusted definitions to change. The changes are staged
so that each stage is small, has a spec-suite and differential-test run before and
after, and lands with the workstream that needs it.

1. (A) Fix what the spec suite finds in the integer core. No change of shape.
2. (C) `Env` gets a precomputed index (`ModIndex`, balanced trees) so that a call or a
   block-type lookup costs O(log n) kernel steps instead of a walk over a list.
   Decoder: expression fuel no longer computed from the length of the remaining bytes.
3. (B) Typed float instructions replace `Instr.fnum`; `Numeric` gets an IEEE 754
   implementation on bit-vectors; NaN choice is a parameter of the host record.
4. (F) `Store` gets an explicit host state `σ`; `Host σ` is a record (imports, NaN
   choice). WASI preview 1 is one instance.
5. (G) Tables become part of the store; function references may point into other
   instances; linking is defined as a host for the single-module semantics, so each
   module is lifted once.

### Checking scheme (C)

Today a node is `execK code env config K` with a concrete continuation and the kernel
runs into the code of every join it jumps to. The modular scheme:

- a *segment lemma* per node, universally quantified over the continuation `k` and over
  the code that follows the segment (`rest`, nested block bodies), so that the kernel
  stops exactly at the segment boundary;
- the node equation is obtained by instantiating the segment lemma; the leaves
  (`seqK … (.ok c)` against the next node) are closed by one unfolding each, which
  needs the continuation combinators and the node functions to carry reducibility hint
  `abbrev`, so that they are unfolded before `execK`.

### Benchmark method

Unchanged from campaign 1 for the existing corpus (now a regression set). For each new
track: programs first, then `bench/splits/<track>.json` frozen by salted hash and
committed before any development on the track; held-out touched only when dev is at
target, every touch logged in `bench/results/HELDOUT_TOUCHES.log`.

## Decisions

- 2026-12-18. **Spec suite version.** The suite is pinned to `WebAssembly/spec` main at
  `281d7a7`, which is the Wasm 3.0 suite. Files for proposals outside this campaign
  (SIMD, relaxed SIMD, GC, exceptions, memory64, multi-memory, typed function
  references) are in the skip list with that reason; inside a file, a module that uses
  such a feature is skipped as a unit and counted.
- 2026-12-18. **Pull requests are stacked** and left open for the maintainer to merge.
- 2026-12-18. **Zig 0.14.1** for the corpus. The campaign 1 results do not record the
  compiler version, so the rebuilt binaries may differ from the ones measured then.
  The baseline was re-measured on this machine (below).

- 2026-12-18. **Scope rule for the spec suite: refusals are skips, wrong answers are
  failures.** `wasm-tools validate --features=-all,<list>` decides mechanically whether
  a module is inside the feature set the semantics claims. Inside the claimed set
  everything must pass. Outside it the semantics may refuse (decode failure,
  `unsupported`, or the runner's `nolink`), and a refusal is a counted skip; an answer
  that differs from the expected one is a failure even outside the claimed set. After a
  skipped or unsupported command the harness marks every instance that may share state
  with it as tainted, and commands on tainted instances are skips (`dep`).
- 2026-12-18. **Implementation limit: 50,000 locals per function** (`Decode.maxLocals`).
  `binary.wast` has a function that declares 2^32 locals and expects "too many locals".
  The decoder now adds up the run lengths before it expands them. The limit is the one
  V8 uses. A module over the limit is not decoded, so nothing false is certified.
- 2026-12-18. **`call_indirect` refuses instead of guessing.** Campaign 1 resolved every
  `call_indirect` through a table computed statically from the element segments and
  ignored the table index. That is wrong when the table is imported, when a segment has
  a non-constant offset, and for tables other than 0. `callIndirectFn` now answers
  `unsupported` in these cases (`Module.staticTable`). Dynamic tables arrive with
  workstream G.
- 2026-12-18. **Validator deferred.** 2,265 `assert_invalid` commands are skipped with
  reason `novalidator`. A validator has to type every instruction, and the instruction
  type changes twice more in this campaign (typed float instructions in B, reference and
  table instructions in G). It is written once, after G, against the final syntax.
  Modules that are malformed (rather than invalid) are already rejected by the decoder
  and counted as passes.
- 2026-12-18. **Leftover branch.** `campaign2/log` on the remote is an empty branch at
  `b173ad4` created by the write-access check. The session cannot delete remote
  branches; the maintainer can remove it.

- 2026-12-18. **NaN results are chosen by an oracle that is part of the host
  (workstream B).** The specification leaves two things open when an operator returns a
  NaN: its sign, and, when an operand is a NaN that is not canonical, its payload (any
  arithmetic NaN). Engines differ (x86-64 propagates the first NaN operand and has a
  negative default NaN, AArch64 a positive one), so fixing one answer in the semantics
  would let the kernel certify statements that are false on a real engine. The semantics
  therefore takes `NanChoice := Nat → BitVec 64 → BitVec 64 → BitVec 64` (opcode, operand
  bits ↦ bits) and builds the result so that every oracle is allowed: canonical operands
  give the canonical NaN with the oracle's sign; otherwise the oracle's bits with exponent
  and quiet bit forced. Every result the specification allows is reached by some oracle.
  The oracle is the field `Host.nan`, so "for every host" includes "for every NaN choice".
  **What the model fixes:** the choice is a function of the opcode and the operand bits.
  An engine that answers differently for the same operation on the same operands at two
  program points (possible in principle when a compiler swaps the operands of a
  commutative instruction at one site and not at another) is outside the model. Making
  the oracle depend on a program point would need instruction identities in the syntax;
  making it stateful would make every float instruction an effect and cost the frame
  contracts their "pure" class. Not done; recorded as a limitation.
- 2026-12-18. **`Host` is a structure** (`call`, `nan`) instead of a function. This is a
  change of the shape of a trusted definition: `host f args st` is now
  `host.call f args st`, nothing else changes for integer programs. Before/after runs:
  the regression of workstream D (before) and of workstream B (after), both listed in
  `bench/RESULTS.md`. Workstream F adds the host state to the same structure.
- 2026-12-18. **The syntax of float instructions is unchanged.** `Instr.fnum opcode` and
  `Instr.other 0xFC sub []` are decoded exactly as in campaign 1 (no decode certificate
  changes); `FOp.ofOpcode` and `FOp.ofOther` give them their meaning inside `plainStep`.
  An opcode without a meaning still answers `unsupported`.
- 2026-12-18. **`Float.lean` is a trusted definition file.** Softfloat by "exact result,
  then round to nearest even" on `Nat`/`Int`; no machine floats anywhere. Evidence: the
  13 float files of the official suite (12,753 assertions, 0 failures), bit-exact
  agreement with V8 on the floats track, 20,000 random operand pairs against native
  doubles for add, sub, mul, div, sqrt, floor, ceil.
- 2026-12-18. **Execution uses a concrete oracle.** `nanX86` reproduces V8 on x86-64
  (SSE propagation, negative default NaN, and the default NaN for `min`/`max` whatever
  the payloads, which is what V8's code for these two does). `w2lrun --nan x86|arm|canonical`.
  With it the differential test compares NaN bits exactly; no vector is compared "up to
  NaN".
- 2026-12-18. **Floats cross the JS boundary as integers.** The JS API canonicalises NaN
  payloads, so the harness generates a wrapper module per test (imports the export,
  takes and returns `i32`/`i64`, reinterprets next to the call). Vectors carry raw bits.

- 2026-12-18. **Float primitives are sealed as functions, not as applications.**
  First version: `F64.binop nan op a b := sealv (binopImpl nan op a b)`, as the integer
  primitives are. Accepting a correct equation was fast, but rejecting a wrong one
  (negative control: `.sub` stated as `.add`) took 6 minutes and 5 GB, because the kernel,
  after the two applications differ, unfolds both `sealv` arguments and tries to compare
  two softfloat computations on symbolic operands. Now `F64.binop := sealv binopImpl`:
  two different applications of an opaque function have nothing to unfold, and all nine
  float controls are rejected in about 2 seconds each. The integer primitives keep their
  form: their bodies are one comparison deep and their controls were always fast.

## Baseline re-measured on this machine

Code at `b173ad4`, this machine (4 cores, 15 GB), Lean 4.37.1, rebuilt corpus (440
modules, 0 build failures).

| Run | Split | Items | All three | Equations | Instructions | Vectors | Lean CPU |
|---|---|---|---|---|---|---|---|
| `c2-baseline-dev` | dev | 1133 | 1133 (100%) | 6,490 | 56,798 | 18,128 (114 traps) | 743 s |
| `c2-baseline-heldout` | held-out | 228 | 228 (100%) | 1,386 | 14,706 | 3,648 (64 traps) | 91 s |

Equation and instruction counts are lower than in campaign 1 (7,853 and 71,209) because
the Zig compiler differs (0.14.1 here; campaign 1 did not record its version). Item
counts are identical.

## Workstream A: what was done

- `lean/Wasm2Lean/Direct.lean`: a direct-style interpreter (`exec`, `invokeD`) and the
  theorems `execK_eq : execK is env c k = k (exec is env c)` and
  `invoke_eq : invoke host fuel m f args st = invokeD host fuel m f args st`. Axioms:
  the standard three. The executables use the direct-style one (loops are tail calls,
  stack depth is the Wasm call depth).
- `bench/spec.py` + `lean/Spec.lean` (`w2lspec`): the official core suite through the
  Lean semantics, per-file table in `bench/results/<run>/SPEC_TABLE.md`.
- Spec suite before and after the decoder and `call_indirect` changes:

| Run | Code | Pass | Fail | Skip |
|---|---|---|---|---|
| `spec-00-baseline` | campaign 1 semantics | 13,972 | 685 | 50,872 |
| `spec-01` | strict decoder, direct style | 14,426 | 0 | 51,103 |
| `spec-01-cps` | strict decoder, CPS | 14,426 | 0 | 51,103 |

  The 685 baseline failures: 528 names that are not valid UTF-8 accepted by the decoder;
  the rest were LEB128 strictness (unused bits, over-long encodings), section order and
  duplicates, mutability bytes, memory-operation flags, the data count section, too many
  locals, element segment kinds, and `call_indirect` through tables that are not static.
  None of them affected a certified equation of the corpus (regression runs `c2-A-dev`
  1133/1133, `c2-A-heldout` 228/228, `c2-A-fuzz`, `c2-A-wild`).
- `bench/controls.py`: ten negative controls (a wrong lifter output must be rejected,
  and at the expected theorem) and four stress cases, run `c2-A-controls`.
- What the skips are (run `spec-01`): `scope:simd` 24,481; `dep` 18,134 (commands on a
  module that was skipped, almost all float files whose module has no semantics yet);
  `novalidator` 2,265; `scope:memory64` 1,996; `text` 1,284 (assertions about the text
  format); `scope:multi-memory` 891; `scope:gc` 778; `scope:function-references` 445;
  `scope:other` 375; `nolink` 158; `scope:exceptions` 103; `scope:extended-const` 85;
  `nosem` 74; `scope:reference-types` 33; `refused` 1. Workstreams B and G turn the
  `dep`, `nosem`, `nolink` and reference-type skips into passes.

## Workstream B: what was done

- **Semantics** (`lean/Wasm2Lean/Float.lean`, trusted, 450 lines; `Semantics.lean`).
  Every f32/f64 instruction and conversion: add, sub, mul, div, sqrt, min, max, ceil,
  floor, trunc, nearest, abs, neg, copysign, the six comparisons, trapping and
  saturating truncation to i32/i64 (signed and unsigned), integer to float, promote,
  demote, reinterpret. Floats are bit patterns; each operation is "the exact result on
  `Nat`/`Int`, then round to nearest, ties to even". No machine floats.
- **NaN.** The sign and payload the specification leaves open come from an oracle
  `NanChoice` (a field of the host): opcode and operand bits to bits. Canonical operands
  give the canonical NaN with the oracle's sign; otherwise the oracle's bits with the
  exponent and the quiet bit forced. Every oracle is allowed by the specification and
  every allowed result is produced by some oracle. A theorem "for every host" therefore
  holds for every NaN behaviour that is a function of opcode and operands. The runners
  take `--nan x86|arm|canonical`; the differential tests use the x86 one (V8 on x86-64).
- **Lifter.** Float terms in equations (`F32.binop`, `F64.toI32 … trap`, …), sealed like
  the integer primitives; the frame analysis treats them as pure.
- **Harness.** Floats cross the JS boundary as integers through a generated wrapper
  module (the JS API canonicalises NaNs); float vector kinds with the boundary values of
  each conversion; an instantiation that traps in V8 has to trap in the semantics.
- **Track `floats`**: 64 programs (C, hand-written wat, AssemblyScript, Zig) written and
  split 51/13 before `Float.lean` existed; 258 modules under up to 6 configurations.
  Out-of-distribution set: 10 float-heavy binaries from public npm packages (FFT,
  resampler, noise suppression, physics, image resize, polygon clipping, 3D geometry),
  1.38 MB, pinned by hash from opcode counts alone before any was lifted.
- **Fuzzer.** binaryen's generator was already producing floats; before B, exports with
  float signatures were not run and float code was lifted as partial. 294 of the 300
  fuzz modules and 1,552 of their 1,894 functions use floats. Under the fuzz rule (every
  equation of every function accepted, no vector disagrees, a vector that reaches an
  instruction without semantics is skipped) all 1,348 exported functions pass (761
  before B). 1,827 of the 1,894 functions are lifted completely; the 67 partial ones, in
  62 modules, reach `memory.init` or `data.drop`, which have no semantics.
- **A lifter bug found by the regression** (a true negative of invariant 2): when the
  host became a structure (function plus NaN oracle), the lifter still applied it as a
  function at import call sites. Lean rejected every module with an import call (one dev
  module, 252 fuzz modules, one third-party module, the host frame control); none was
  accepted wrongly. One-line fix; only the failed modules were re-run.

Dead ends in B:

- Sealing the *application* of a float primitive (`sealv (impl a b)`), as for integers: a
  wrong claim was rejected only after minutes, because the kernel unfolded both sides
  and compared two softfloat computations on symbolic operands. Sealing the function
  (`sealv impl`) leaves nothing to unfold: rejection in 2 seconds.
- Passing floats through the JS API as numbers: NaN payloads are canonicalised at the
  boundary, which hides exactly the cases worth testing. Replaced by the wrapper module.

## Workstream C: what was done

Read this before touching `lift.py`, `Cert.lean` or `Slice.lean`.

**Node equations (modular scheme, commit `de701db`).** Every function is cut into
segments of at most 200 instructions. `f.gN R1 … Rn` is the code of a segment with its
nested bodies as parameters; `f.nN.seg` states what `execK` does on that code for every
continuation `k` (closed by `kernel_rfl`); the node equation `f.nN.eq` is an instance of
it (`kernel_exact`). Loop headers go through `loopK_succ`, calls through `invoke_succ`.
The continuation combinators `seqK`, `blockK`, `loopStepK` became `abbrev` in
`Semantics.lean`: a reducibility hint only, the definitions are unchanged (spec suite
re-run after the change).

**Decode certificate by byte ranges ("design S", commits `acee5f3`, `afb9e1b`).** The
file is written once, as a balanced tree of 256-byte numerals (`Decode.File`, in
`Slice.lean`). Every fact is about a byte range of that one file:
`Reads F p a b x` (parser `p` reads `x` from bytes `[a, b)` and leaves the rest) and
`Parses F dc c a b code t` (the instruction parser, for every fuel `≥ c`). A *leaf* is
one kernel evaluation over at most 1024 bytes (`Reads.leaf`, `Parses.leaf`); everything
above the leaves is a lemma application that compares literal endpoints
(`Reads.vec_cons`, `Parses.items_block`, `sectionBody_*`, `sections_sec`, …), so the
kernel never walks a long list. `decode_of` assembles `decode file.bytes = some module`.
Data segments appear in the module literal as slices of the file, not as copies.

**Several files.** `Blob` (the bytes), then `C<k>` (function bodies and their decode
facts, independent of each other), then `Module` (sections, the module literal,
`decode_eq`), then `F<k>` (node functions and equations, independent of each other),
then the root file with `#w2l_audit`. `wasm2lean/check.py` runs the levels in order and
the files of a level in parallel.

**Lean keeps a rejected theorem as an axiom.** After a kernel rejection Lean 4.37
reports the error and adds the declaration as an axiom, so later declarations still
elaborate. Soundness of the pipeline therefore rests on two checks, both enforced by
`check.py`: any error message fails the module, and `#w2l_audit` roots at every theorem
*and every axiom* of the namespace, so a rejected declaration shows up as a
non-standard axiom whether or not anything depends on it. The negative controls test
both (`bench/controls.py`, 32 controls).

**Result.** `brotli-wasm` 3.0.1 (`pkg.web/brotli_wasm_bg.wasm`, 1,056,860 bytes, 944
functions, 159,699 instructions): decode certificate and all 11,530 equations accepted
by the kernel on the first attempt, 36 files, 6.7 minutes of wall time with 3 processes,
17 CPU-minutes, peak 3.0 GB per process. (The commit message of `afb9e1b` says
"brotli-wasm 1.5.x"; the version is 3.0.1.)

**Benchmark track.** `bench/tracks/large`: ten generated C programs, 64 KB to 1.28 MB of
wasm, 18,945 exported functions; split frozen in `bench/splits/large.json` (commit
`a7eda58`) before any run on it. Out-of-distribution set: nine npm packages pinned in
`bench/tracks/large/ood.json`, fetched by `bench/fetch_npm.py`.

## Workstream D: what was done

Branch `campaign2/D-memory`, stacked on `campaign2/C-scale`. Nothing here touches the
trusted definitions.

**Lemma library** (`lean/Wasm2Lean/MemCore.lean`, `MemLemmas.lean`, the second one generated
by `lean/tools/gen_memlemmas.py` for the four widths):

- byte level: `Mem.byte`, `ext_of_bytes`, `get!_writeLE`, `readLE_writeLE_same/disjoint`;
- `readN`/`writeN` and, per width, `read8..64`, `write8..64` with size, pages and maxPages
  preservation, read-over-write (same address, disjoint ranges, all 16 width pairs),
  write-write commutation, `load_eq_some/none/some_iff`, `store_eq_some/none/some_iff`;
- frames: `EqOn P m m'`, `EqAbove s`, `EqOutside lo hi` with reflexivity, transitivity,
  monotonicity and the read and write rules;
- `grown`, `filled`, `copied` with their size and byte lemmas (growing keeps every byte);
- typed views `u8s/u16s/u32s/u64s m a n` (a region read as a list of words) with length,
  indexing, frame rules and write-at-index rules.

**Frame contract** (`lean/Wasm2Lean/Frame.lean`): an effect per function, four facts:
may it write memory, may it grow memory, which globals may it set (bit mask), or `top`
(anything, used for imports and what they can reach). `Frame.sound` is proved once, by
induction on the size of the code, for the CPS interpreter: if every function body passes
the syntactic check `checkFn` against the effect table, and the table elements do, then
every invocation at every fuel satisfies the relation of its effect (bytes kept unless
`wr`, size kept unless `gr`, maximum kept always, globals outside the mask kept). The
lifter computes the effects by a fixpoint over the call graph and emits the table; the
kernel evaluates `checkFn` per function (`krfl%`). The theorem per function is
`fN.frame : FSat (Eff.R effs.eK) st (invoke host fuel module N args st)`, for every host:
imports have effect `top`, so no hypothesis on the host is needed. Coverage metric: a
function counts as having a frame contract when its effect is not `top` (the theorem
`frame.count` states the number, kernel-checked).

Decision: the effect lattice is deliberately small (no address ranges). Ranges would need
a pointer analysis that the lifter cannot justify to the kernel cheaply; the per-function
memory behaviour in terms of addresses is given by the stack-free summary instead.

**Stack-free summaries** (`lean/Wasm2Lean/Summary.lean`, `wasm2lean/props.py`,
`bench/props_run.py`). An unoptimised build keeps every local in its shadow-stack frame.
The summary of a function is a theorem

    fN.stackfree : K ≤ sp → sp ≤ mem.size → (separation hypotheses) →
      FRes.view (sp - K) sp (fN host (fuel + D) mem sp … args) = <result>

where the result does not depend on the stack pointer except as the bounds of the view
and in the restored globals: no address, no value and no call argument mentions it.

- The right-hand side is not written by the lifter. The command `w2l_summary` runs a
  tactic on `Hold lhs ?rhs` and records what comes out. A wrong rule set can only yield a
  weaker or a failed summary, never a false one.
- `FRes.view lo hi r` is the outcome seen outside `[lo, hi)`, the dead range below the
  stack pointer. Views commute with every write (`Mem.outside_write*`, unconditional);
  writes that fall into the range disappear (`MemView.write*_dead`).
- Separation hypotheses are found by the command, not by the lifter: for every address
  `e` that the result reads or writes outside the frame, and for every separation side
  condition of a rule that could not be proved, it adds `e + width ≤ sp - K ∨ sp ≤ e` and
  runs the tactic again, until nothing new shows up. Only addresses that are really
  accessed are constrained; parameters used as plain numbers get no hypothesis.
- Calls: for a callee with a summary, `fN.callsx` is the call site
  `callRetK … (fN …) k …` with the summary pushed through and `k` applied at the leaves.
  Callers use it as a rule applied from the outside. `K` is the deepest chain of frames,
  `D` the call depth. Recursion, indirect calls and calls to imports get no summary.
- Stores and loads are rewritten from the outside in (`↓ optK_store*_some/_total`), so the
  continuation is applied to an explicit memory before `simp` looks inside it.

Dead ends in D:

- A view "at and above the stack pointer" (`Mem.above`): it forgets static data and heap
  below the stack, which is where they are in a stack-first layout. Replaced by the view
  outside the dead range.
- Separation hypotheses for every i32 parameter: over-constrains parameters that are
  numbers. Replaced by discovery from the result.
- Post-order rewriting of stores under `optK`: `simp` first visits the continuation,
  where the memory is a bound variable with unknown size, and the total forms it produces
  there never simplify again (2000+ steps, then "maximum number of steps"). Fixed by the
  `↓` rules.
- `omega -splitDisjunctions`: truncated subtraction (`sp - 16`) is handled through the
  same mechanism, so this breaks every frame bound. The discharger instead drops the
  separation hypotheses whose address does not occur in the goal, then calls `omega`.
- `attribute [local reducible] Tuple` is refused for imported definitions in Lean 4.37
  unless `allowUnsafeReducibility` is set; without it the call rules cannot match the
  product types that call sites write. It is set in the generated summary file only.

## Workstream F: what was done

### The host interface (trusted change, "semantics v2")

- `Store σ` is `mem`, `globals` and `world : World σ`; the world is the host state
  `hs : σ` (any type) and the trace of calls made to the host, newest first. An
  `Event` records the callee (import index, or table and entry for an indirect call that
  leaves the instance), the arguments, the size of the memory at the call, and the
  results (`none` when the call did not return). The trace is written by the semantics
  only; a host cannot read or forge it.
- `Host σ` is a record: `call f args mem globals hs : HRes σ` (an imported function sees
  the memory and the globals of its caller and its own state, and returns all three),
  `nan` (workstream B) and `indirect` (who owns the table; `none` for a module on its
  own, used by linking).
- A lifted function is now `fN host fuel mem w g… a…`, with `w : World σ`. Theorems are
  stated for every `σ` and every host unless they name the WASI model.
- Before and after: the regression of workstream B (`c2-B-*`, before) and the one of this
  workstream (`c2-F-*`, after). The spec suite is unchanged at 27,177 pass, 0 fail in both
  interpreters.

### Traps and exits keep the store (issue #6, "semantics v3")

Main fixed the campaign-1 semantics so that `Res.trap` and `FRes.trap` carry the store
(`cd6f7ef`). This branch had diverged before that and had its own outcome types, which
carried only the world. The merge keeps main's correction and extends it to everything
this workstream added:

| | carries |
|---|---|
| `Res.trap st`, `FRes.trap st` | the whole `Store σ`: memory, globals, host state, trace |
| `Res.exit code st`, `FRes.exit code st` | the same, at the `proc_exit` |
| `HRes.trap mem globals hs`, `HRes.exit code mem globals hs` | what the host hands back when it stops: the caller's memory and globals (a host may have written them before it stopped; in a linked program the host of an instance is the rest of the program) and its own state |

`hostRes` builds the store of a trapped or exited host call from what the host returned
and appends the call to the trace, so a trap inside an imported function is on the trace
of the caller with `ret = none`.

What is observable, and where (the answer to "which effects remain observable on WASI
exit, separately from recoverable traps"):

- **A trap is recoverable for the embedder.** The instance stays alive; the next
  invocation starts from the store the trap left. So memory, globals, host state and
  trace at the trap are all observable. `lean/Spec.lean` keeps the trapped instance's
  store; `w2lwasi --then EXPORT` calls a reader on it.
- **`proc_exit` ends a WASI command.** By the WASI application ABI the instance is not
  entered again, so an embedder observes the exit code, the host state (standard output
  and error, the files, the descriptors) and the trace. The semantics still carries the
  memory and the globals at the exit (`FRes.exit code st`), because nothing in core
  WebAssembly forbids calling another export afterwards, and both reference runtimes
  allow it; `bench/trap_store.py` does exactly that and the three agree.
- **A call of the model that does not return writes nothing.** `hcall` applies the
  writes of a call only when the call returns. `hcall_contract` proves it: for `.exit`,
  `fn = .procExit ∧ mem' = mem ∧ globals' = globals ∧ s' = s`; for `.trap` (only the
  strict host traps), `strict = true ∧ mem' = mem ∧ globals' = globals ∧ s' = s`.
  Everything the program did before the call is in `s` already (output written by an
  earlier `fd_write` stays written).

Which guarantee holds where:

| statement | return | trap | exit |
|---|---|---|---|
| lifted equations (`fN.eq_*`, node and segment lemmas) | exact store | exact store | exact store |
| frame contract (`Frame.FSat`, `RSat`) | relates the store before to the store after | to the store at the trap | to the store at the exit |
| interface contract of a host (`Wasi.Contract`, `Wasi.Kept`) | required | required | required |
| stack-free summary (`FRes.view`) | memory outside the dead frame, globals, world | **world only** | **world only** |

The last row is deliberate: a summary removes the bytes of the stack frame the function
used, and at a trap the frame is not dead (the stack pointer global was not restored),
so there is no frame-free memory to state. The summaries say this in their docstring;
a proof that needs the memory at a trap uses the equations, which have it.

All of the following changed together in the merge commit `0b88f1f`: `Semantics.lean`,
`Direct.lean` (the proof `invoke_eq` that the two interpreters agree went through with
the new types), `Frame.lean` (the field `Policy.h_w`, which said "the world of a trap is
related to the world before", is gone: the store of a trap satisfies the same relation
as a returned store), `Summary.lean`, `Wasi.lean`, `WasiContract.lean`, the lifter
(`trap_leaf` captures the store before the trapping instruction's own effect), the
property generator, the controls, the showcase.

Evidence that the correction is real and stays:

- `bench/trap_store.py`: 16 scripts, 77 steps, on live instances. Every trap is followed
  by a reader on the same instance. Covered: writes of a callee; three nested callees
  with overlapping writes; trap after trap; a loop that traps after some iterations;
  recursion; `call_indirect` with a wrong type, a null entry and an index out of bounds;
  `memory.grow` before a trap; stores, `memory.fill` and `memory.copy` that are partly
  out of bounds (nothing is written); an imported function that returns between the
  writes and the trap; an imported function that traps itself; a start function that
  traps; WASI programs that write output and are written to by the host
  (`fd_write`, `args_sizes_get`) before a trap or `proc_exit`, also in a callee; readers
  that trap again. The semantics in both interpreters, Node and wasmtime (its Python
  embedding, which keeps an instance alive across a trap; the CLI cannot) agree on every
  step, and every case states the values that must be read.
- Negative controls (`bench/controls.py`, ids `trap-*`): seven wrong equations about the
  store of a trap, each rejected by the kernel: memory rolled back, a global rolled
  back, the callee's store dropped, the caller running on after a callee trapped, the
  store of a division trap taken before the preceding store, the store dropped at a
  host trap, the store dropped at a host exit.

### What the correction did to the compiled interpreters, and the repair

Found by the rerun the issue asks for, not by a wrong value: the WASI dev track came
back with 290 of 292 items (`c2-F-wasi-dev`). The two others, `c_primes` and
`c_random_clock` built with `zig cc -Os`, printed the right output on the model but
needed more than the 120 s the track allows. Run alone they still did
(`c2-F-wasi-dev-retry`): the sieve of 100,000 took 269 s in the `zig cc` build and 1.4 s
in the wasi-sdk build of the same source.

The cause is in the correction itself and is on `main` as well. Compiled Lean updates a
byte array in place when nothing else refers to it and copies it otherwise. Since a trap
carries the store, a store instruction reads

    storeK op c.store.mem ea v (fun m => k (.ok …)) (k (.trap c.store)) (k .invalid)

and the trap result, which refers to the memory, exists before the write. Every store
therefore copies the whole memory. A module from wasi-sdk has two pages and nobody
notices; `zig cc` gives a C program 257 pages (16.8 MB), where a store costs 1.45 ms. The
compiled CPS definition is worse off: it also keeps the copies until the call returns
(200,000 stores on **one** page run out of memory at 13 GB). Before the correction the
same loop of 200,000 stores on 257 pages took 1.5 s.

| 200,000 `i32.store8` in a loop, 257 pages | seconds |
|---|---:|
| before the correction (`campaign2/C-scale`, compiled CPS) | 1.5 (with 200,000 loads) |
| after the correction, direct style (`001737b`) | 290 (1.45 ms per store; measured on 20,000) |
| after the correction, compiled CPS | killed: out of memory |
| direct style with the repair (`d0d3302`) | 0.3 |

The repair leaves the trusted definitions as they are. `Direct.lean` gets `storeD`,
`fillD`, `copyD`, `callD` and `hostCallD`, which take the configuration apart first and
test the bounds before they write, and the theorems that they are the functions they
replace (`storeD_eq`, `fillD_eq`, `copyD_eq`, `callD_eq`, `hostCallD_eq`). The direct
`step` uses them; `plainStep_eq` and `invoke_eq`, which state that the direct-style
interpreter computes what the CPS semantics computes, are proved against the unchanged
semantics as before. Calls were part of it: the caller's stack and locals used to be read
from the configuration inside the return continuation, which kept the caller's store
referenced while the callee ran, so the first store of every callee copied the memory.

Consequences, stated so that nobody reads more into a number than is there:

- All runners now execute the direct-style interpreter by default, `w2lrun` (the
  differential runner of the campaign-1 corpus) included; until this commit `w2lrun` ran
  the compiled CPS definition. `--cps` selects the compiled reference definition in every
  runner. The numbers of the corpus tracks from `c2-F2` on are produced by the
  direct-style interpreter; by `invoke_eq` they are statements about `invoke`.
- The compiled reference definition (`--cps`) still copies and keeps. It is used for
  cross-checks on short runs: the official suite (`spec-cps`), the trap regression, and
  2,000 iterations per case in `bench/inplace.py`. It is not fit for long runs. Making
  it so needs either a `@[csimp]` replacement of `plainStep` inside the trusted file or
  a different shape of the three memory instructions in the trusted definition; neither
  was done here (see "Not done in F").
- `memory.copy` still duplicates the memory once per instruction (`ByteArray.copySlice`
  with the same array as source and destination), as it did before the correction.
- A host call still copies the memory once when the host writes to it and the embedder
  went through `callFn` of the trusted semantics rather than `callFnD`.

`bench/inplace.py` (step `inplace` of `bench/regress.py`) keeps it that way: 200,000
stores on 257 pages in a loop, in a callee, one store per call for 50,000 calls, 20,000
`memory.fill`; each case is limited to 30 s and to four times the memory plus 200 MB of
resident set, and on one page both interpreters must give the same answers and memory
checksums.

### The WASI preview 1 model (`lean/Wasm2Lean/Wasi.lean`)

- State: file descriptors, files and directories (a tree below one preopened directory),
  arguments, environment, standard input, standard output and error as byte lists, a
  clock that advances by a fixed step per read, a linear congruential generator for
  `random_get`, and a counter of calls that were given a pointer out of bounds.
- 32 functions: `args_get`, `args_sizes_get`, `environ_get`, `environ_sizes_get`,
  `clock_res_get`, `clock_time_get`, `fd_advise`, `fd_close`, `fd_datasync`,
  `fd_fdstat_get`, `fd_fdstat_set_flags`, `fd_filestat_get`, `fd_filestat_set_size`,
  `fd_pread`, `fd_prestat_get`, `fd_prestat_dir_name`, `fd_pwrite`, `fd_read`,
  `fd_readdir`, `fd_seek`, `fd_sync`, `fd_tell`, `fd_write`, `path_create_directory`,
  `path_filestat_get`, `path_open`, `path_remove_directory`, `path_rename`,
  `path_unlink_file`, `proc_exit`, `random_get`, `sched_yield`. An import that is not
  one of these has no semantics (`unsupported`), never a guessed one.
- The memory contract of a call is data: `access fn args mem s : Option Access` lists the
  ranges the call reads and the ranges it may write, computed from the arguments (and,
  for vectored I/O, from the vectors in memory). `hcall` checks them before the call and
  checks afterwards that every write the call made is inside a declared range.
- Two modes, because the two reference runtimes differ on purpose: lenient (a refused
  pointer or enumeration value returns an error number, as Node's `uvwasi` does) and
  strict (it traps, as wasmtime does).
- Theorems (kernel-checked, standard axioms):
  `hcall_contract` (what every call keeps, above);
  `host_contract` (the model satisfies `Wasi.Contract` in both modes);
  `Contract.hostOK` (**a host that satisfies the interface contract keeps the frame
  relations of the imports**, so the frame contract of every function holds for every
  host satisfying the contract, not only for the model);
  `hcall_strict_inBounds` (when a call of the strict model returns, every range of its
  contract lies inside the caller's memory);
  `hcall_lenient_fault` (the lenient model answers `EFAULT`, changes nothing and counts
  the call).
- `Wasi.lean` is trusted only for theorems that name the model. Theorems "for every host
  satisfying the contracts" do not depend on it.

### Running and comparing

- `wasm2lean wasi-run prog.wasm [-- ARGS]` (and the binary `w2lwasi` behind it): runs a
  command on the reference semantics and the model. Options for standard input,
  environment, a preopened directory, the files left behind, `--strict`, `--calls` (host
  calls per import and the number of pointers out of bounds), `--then EXPORT`.
- `bench/wasi.py`: every program runs on the model, under Node's `node:wasi` and under
  wasmtime 45 with the same arguments, environment, standard input and files; exit
  status or trap, standard output, standard error and the files left behind are
  compared. An item is a (module, case) pair and passes when the module is lifted
  completely, kernel-certified with a clean audit, and the three runs agree.
- The four programs on which Node and wasmtime disagree with each other
  (`bench/tracks/wasi/divergent`) were taken out before the split was frozen; the model
  is run both ways on them and each run is compared with the runtime of its kind.

### The track

60 programs written before any of the model existed and split 80/20 by salted hash
before development (`0d400ab`): C (wasi-sdk 29 and `zig cc`), Rust (`wasm32-wasip1`,
two profiles), Zig (two modes) and hand-written WAT; 108 modules, 88 dev and 20
held-out. Out of distribution: the official `wasi-testsuite` of the WASI subgroup
(`bench/wasi_fetch.py`, pinned commit; AssemblyScript, C and Rust programs that nobody
here wrote or compiled).

### The host-interaction report

For every exported function the lifter reports which imports it may call and which it
never calls. "Never calls" is a theorem: it is read off the import mask of the
function's kernel-checked frame contract (`Eff.imp`), whose statement includes that
every event the function adds to the trace is a call of an import in the mask.

"Every pointer passed to the host is in bounds" has three forms. For one run: the
runner reports the model's fault counter (`faults = 0`), and `hcall_lenient_fault` says
the counter counts exactly the refused calls. For all runs of a function: it is the
statement "the function does not trap at a host call under the strict model", by
`hcall_strict_inBounds`; proving it for a given function is a `no-trap` proof and
belongs to workstream E. For every host: not a statement about the program at all,
since an arbitrary host need not look at its pointers.

### Results after the correction (`c2-F2`)

Table and per-step time and memory: `bench/RESULTS.md`, section F, and
`bench/results/c2-F2-regression/REGRESSION.md`.

- WASI dev 292 / 292 (first rerun 290: the store copy). Held-out, first touch: 58 / 62.
  The four are `c_stat` printing `st_size` of a directory, which Node and wasmtime take
  from the host file system (4096 here) and the model answers with 0. Decision: the model
  is not changed to print this machine's number, and no later number is reported.
- Official `wasi-testsuite`, first touch: 72 / 72 modules lifted and certified; the model
  agrees with both runtimes on 40. 20 of the others import a function without a model,
  12 are gaps of the model in directory descriptors, timestamps, rights and `O_APPEND`
  (list in `bench/results/c2-F2-wasi-ood/summary.txt`). Nothing was changed afterwards.
- One stack-free summary of the dev split (`c/utf8`, `wopt-O3`, function 2) was no longer
  proved after the correction: the view tactic ran into `simp`'s default step limit,
  because the trapping alternatives now contain the memory. The error is raised inside
  `w2l_view`, not `w2l_sf` (the line number of the error points at the second theorem of
  the function; easy to misread). Limit raised to 4,000,000 (`w2l_steps`); 595 / 603 as in
  workstream D.
- The harness (`bench/wasi.py`) crashed on a dangling symbolic link a suite program
  leaves in its directory; links are now recorded by their target.
- The machine restarted three times during the run; every step that was cut was resumed
  with `--resume`.

### Not done in F

- 14 functions of preview 1 have no model: `fd_allocate`, `fd_fdstat_set_rights`,
  `fd_filestat_set_times`, `fd_renumber`, `path_filestat_set_times`, `path_link`,
  `path_readlink`, `path_symlink`, `poll_oneoff`, `proc_raise` and the four `sock_*`.
  A program that imports one is lifted and certified, and runs until it calls it.
- No symbolic links, no rights, one preopened directory, no timestamps.
- The pointer-bounds statement is proved for the model's calls, not yet for whole
  functions on all inputs (workstream E).
- `wasmtime` rejects exit codes of 126 and above; the model follows Node there.
- The official WASI test suite: 32 of 72 programs do not agree with both runtimes (20
  for a missing function, 12 for gaps in directory descriptors, timestamps, rights and
  `O_APPEND`; see the results above). Directory sizes are 0 in the model.
- The compiled reference definition (`--cps` in the runners) copies the memory on every
  store and keeps the copies since traps carry the store; only the direct-style
  interpreter was repaired (see above). The same holds on `main`.
## Workstream G: what was done

### The linking semantics (`lean/Wasm2Lean/Link.lean`)

A program is a list of modules, each registered under a name and instantiated in order.
An import is bound to an export of an earlier instance with that module name (a
function, the memory, a table or a global) or, when no instance has the name, to the
outside. Nothing was added to the semantics of a single module: while instance `i` runs,
everything that is not instance `i` is its host (`Link.host insts ext fuel i`), and the
host state is the state of the whole program (`PState`: every memory, global and table
at an address, the state of the outside, the trace). A call of an import bound to
function `g` of instance `j` commits the caller's memory and globals to the program
state, checks out what `j` sees, runs `invoke` on `j`'s module with `Link.host … j` as
its host, writes the callee back and hands the caller its memory and globals again from
the program state. `call_indirect` through a table that more than one instance can reach
is the same step on the table entry (`Host.indirect`).

Because an instance sees the others only through `Host`, and every theorem a module is
lifted with is stated for every host, **a module is lifted once** and its equations hold
in every program it is linked into. `Link.lean` is trusted for theorems about linked
programs and for nothing else; `Semantics.lean` did not change in this workstream.

### Traps roll nothing back (issue #6)

The first version of `Link.lean` restored the caller from a copy made before the call
and dropped the callee's store when the callee trapped (its header said so, lines 40-45
of that version). Issue #6 asked for the WebAssembly behaviour: a trap stops execution
and leaves every write in place. The correction, on top of F's (`Res.trap`, `FRes.trap`
and the exits carry the store):

- `back` writes the callee's store to the program state whether the callee returned,
  trapped or exited. The caller then gets its own memory and globals **from the program
  state**, never from a snapshot taken before the call, which could be older than what
  the callee, or something the callee called, wrote into a shared memory or global.
- `outside` (a call of the embedder) and both top-level paths (`callWith`, and the end
  of `instantiate` for a start function) do the same, so the state a trapped call leaves
  (`PRes.trap`) holds the latest writes of every instance that was running, at every
  level of the call chain, and the next call into the program starts from it.
- A start function that traps leaves what it wrote into an imported memory or global
  with the owner; the instance that trapped is not registered, the owner survives.
- An exit (`proc_exit` through any number of instances) keeps the store in the same way.
  Which effects are observable after an exit and which after a trap is specified with
  the WASI model in F's section; the linking layer treats the two alike.

How it is tested (`bench/trap_store.py`, 27 cases, 163 steps; rerun as `c2-G3` on the commit with the final F merged in): each case is a script of
calls on **live instances**; after a trap a reader export is invoked and must see the
writes. Six runners execute every script: the direct-style interpreter and the
reference definition for one instance, both again through the linking semantics, V8
(`bench/live.py` keeps the instances alive through the JavaScript API) and wasmtime
(through its Python embedding, `bench/live_wasmtime.py`, for the same reason). The cases
of issue #6 are all there: the callee that stores 7, sets a global to 9 and executes
`unreachable` (the next instruction of the caller does not run; the next invocation
reads 7 and 9), shared memory, imported mutable globals, A → B → C with writes at every
level, indirect calls across instances, re-entrancy (B calls back into A before it
traps), overlapping writes (so that a restore from a stale snapshot shows as a wrong
byte), a trapping start function inspected through the surviving owner, and WASI
programs of several modules that exit or trap after writing.

That the tests would notice a wrong semantics is measured, not assumed
(`bench/trap_mutants.py`): 13 mutants of `Link.lean` and of the runners, each losing,
rolling back or failing to write back state at a trap or an exit in one way (restore
the caller from the snapshot, drop the callee's store on a trap, skip the commit in
`outside`, keep the old state at the top level, and so on), are built in a copy of
`lean/` and run against the same cases. All 13 are killed; the unmodified copy passes.

### Link certificates (`wasm2lean link NAME=a.wasm NAME=b.wasm …`)

Every module is lifted on its own, as `wasm2lean lift` does. The link file then states,
for the kernel to decide: `linked` (`Link.link program = .ok layout`: what every import
is bound to, the addresses, which instances keep a table of their own, as the linking
semantics computes it from the module literals); one equation `iK.impF` per function
import (inside the program, calling import `F` of instance `K` is `invoke` on the
module of the instance it is bound to, so the equations of the two modules compose);
and `iK.priv` for an instance whose table no other instance can reach (its host has no
`indirect` hook, which is what its frame contracts ask for). The Python layout is
untrusted: a wrong one is a rejected `linked`. Twelve negative controls say so: an
import bound to the wrong function or the wrong instance, an outside import claimed
inside and the reverse, a shared memory claimed own, a global at the wrong address, a
shared table claimed private and the reverse, changed limits, and two programs that
must not link at all (a function type and a memory limit that do not match).

### The track and the numbers

`bench/tracks/multi`: 43 programs of 2 to 4 modules, written before any of them ran on
the linking semantics and split 34/9 by salted hash (one dev program ran once on the
model while the C build recipe was tried; recorded in the track's `build.py`). Families:
hand-written WAT (every kind of import, start functions, segments written into imported
memories and tables, shared tables in both directions, re-entrancy, traps), C modules
that share one memory and one function table, Rust `no_std` crates, and WASI commands
made of several modules. An item is one case of one build of a program; it passes when
every module is lifted completely, the modules and the link certificate are accepted by
the kernel, and the model agrees with both Node and wasmtime.

Numbers are in `bench/RESULTS.md`, section G. In short: held-out, first touch, 73 of 73;
dev 253 of 261, the 8 failing items being two programs with a stated cause each
(`bulk_shared` uses `memory.init`/`data.drop`, which have no semantics yet; in
`global_chain` one instance imports the same global twice, which the layout merges and
the lifted equations do not cover). The official suite's 34 files that link instances
(`register`) pass on the linking semantics: 761 assertions, 0 failures, 27,590 over the
whole suite in both interpreters. First touch (`c2-G-speclink-first`) was 27,543 passes
and 6 failures, all six in the linking files (712 of 718 there); two fixes followed
(the current size of a memory at link time, and taint along imports from an instance
that did not instantiate).

### Fuzzing linked programs (`bench/fuzz_link.py`)

Every random module of the single-module fuzzer becomes the middle of a program of three
modules: a support module that defines its imports, the random module unchanged, and a
main module that imports every export and re-exports a wrapper. Every call then crosses
two instance boundaries with random signatures, and the random module's memory, globals
and table live in an instance that is not the one called. 3,942 items: the model agrees
with both runtimes on 3,940. The two others are NaN bit patterns on which Node and
wasmtime differ from each other; the model gives Node's in both. 2,852 items
(72.35%) also have every module lifted and certified; the rest are programs whose random
module uses `memory.init` or `data.drop`.

### Not done in G

- Component Model, WASI 0.2 and 0.3 (the stretch goal): nothing. The linking here is
  core-module linking by name, what `wasm-ld`-style multi-module programs and the
  JavaScript API do.
- Tables are written by element segments at instantiation only: no `table.set`,
  `table.grow` at run time, and `memory.init` / `data.drop` have no semantics.
- An instance that imports the same global twice (two names for one address) is linked
  and run, but its lifted equations are not connected to the program (`global_chain`).
- Imports are matched against declared limits; the outside is one host (the WASI model
  in the runner), a memory, table or global imported from the outside is fresh and zero.
- Frame contracts apply inside a program to instances that keep a table of their own
  (62 of 118 in the dev split); an instance whose table is shared can be re-entered
  through it, and its contracts are stated for a host without that hook.

## Workstream E: what was done

### The commands

    wasm2lean prove no-trap|terminates|frame|all FUNC module.wasm     (FUNC,FUNC or --exports: a table)
    wasm2lean equiv a.wasm b.wasm [--func NAME]

Both lift the module, let Lean certify it, and then ask Lean for the property. The Python
side (`wasm2lean/prove.py`, untrusted like the lifter) writes only the left-hand sides.
What a theorem says is computed by Lean (`w2l_summary`), and a property counts only if
Lean added the theorem and its axioms were printed and are the three standard ones, plus
at most `bv_decide`'s. A theorem that needed `bv_decide` is reported with its axioms and
counted apart, never as kernel-only. A proof that Lean admitted after an error carries
`sorryAx` and is reported as not proved.

For a function without loops whose callees have none, the node equations substitute into
one finite tree, and Lean derives

| theorem | statement |
|---|---|
| `fN.sx` | the function as one tree, frame traffic resolved |
| `fN.trapsx` | `FRes.isTrap (fN …) = <test>`: the exact trap condition; `false` when it never traps |
| `fN.oofx` | `FRes.isOof (fN …) = <test>`; `false`: the stated fuel is enough (the termination bound) |
| `fN.obsx` | what a caller observes: results, trap or exit code, host trace |
| `eqvK` | `(FRes.obs (A.f …) = FRes.obs (B.g …)) = True` for two builds, and `eqvK.holds` |
| `fN.frame` | the frame contract of workstream D, proved with the module |

When a test is not `false`, the equation still holds and the test is the residual goal:
the exact condition under which the function traps, printed by the command. When an
equivalence is not proved, the command prints the two trees and the case that stayed
open.

Equivalence is a case analysis directed by the two trees (a test both share is decided
once), and at the leaves: the same term, contradicting hypotheses (`omega` for numbers),
the same operations in another order (ordered commutativity rewriting), or equal bit vectors (`bv_decide`, 20 s).

### Loops

Scope of this version: loops that are not nested, in a function that does not use the
memory, with loop-free callees. Lean computes the trap test of one iteration (`h.trap1`),
takes it as the candidate invariant and proves by induction on the loop fuel that no trap
follows where it is false (`fN.loop_nt`). When the test at entry is `false` the function
never traps (`fN.never_traps.holds`). Verdicts: proved, proved under a computed condition
(sufficient, not exact), not proved. Termination of loops is not attempted: the fuel
bound is stated for loop-free functions only.

The candidate is not always inductive. On the dev split 104 loops are in scope: 89 are
proved for all inputs, 3 under a condition, and 12 are not proved (`factorial`, `primes`
and `powmod` in optimised builds, where the trap test of iteration k+1 does not follow
from that of iteration k; the solver returns the counterexample to the induction step).

### What the first full run found, and the fixes (`c2-E-dev-01` to `c2-E-props-dev`)

The first run over the whole dev split proved 913 of 1,060 loop-free pairs (86.1%).
Causes of the open ones, by reading the open case Lean reports:

- `br_table` tests (`I32.isIdx v j`, defined through `toNat`) were opaque to the solver:
  now rewritten to `v == j` (`I32.isIdx_bv`). Sparse `switch` statements compiled to
  comparisons in one build and to a table jump in another are proved.
- `a % b` against `a - a / b * b` (clang with and without optimisation): SAT solving does
  not get through a 32-bit division in 20 s. Two lemmas (`sub_udiv_mul`, `sub_mul_udiv`)
  normalise the second form first.
- `a * b + (a ^ b)` against `b * a + (b ^ a)` in 64 bits: closed by ordered commutativity
  rewriting before the solver is tried (and so kernel-only).
- A separation condition on a **constant** address was not recorded (the sum `1024 + 4`
  had been evaluated to a literal before the failure was logged), so the properties of a
  function that writes its frame and reads a static variable were not derived, and every
  pair with that build failed with it. Fixed in `w2l_omega`.

### After the handover (commit `2af2790` and later)

The handed-over code (`c92b04c`) had no complete run. Its run (`c2-E-props-dev`, committed
as the baseline): 995 of 1,060 loop-free pairs proved equivalent (93.9%), 24 of them under
a data-segment hypothesis; 33 not attempted (32 of them because of an indirect call). Then:

- **Calls through a table.** A `call_indirect` through table 0 is planned when the table
  is static in the sense of the semantics (`Module.staticTable`: not imported, every
  active segment for table 0 at a constant offset; checked by the kernel in each proof),
  has at most 256 entries, no entry of the call's type is an import, and at most 16
  functions can be reached. Per call type the prover writes two lemmas,
  both proved in the file: `ciT.tab` reads the table by evaluation in the kernel
  (`lookupT module FT k = [some 3, none, …].getD k none` for every `k`, from
  `lookupT_table`, which checks the bound and each entry by `decide`), and `ciT` turns
  `callIndirectFn` into a test of the index (`bif I32.isIdx i 0 then f3 … else … .trap`).
  The equations of the lifter are unchanged: `callIndirectFn` is the trusted semantics,
  and `callIndirectFn_lookupT` connects it to `lookupT` for a host that does not manage
  the table (`host.indirect = none`, a hypothesis of every statement that needs it: a
  linked program has other rules for its tables).
- **Equivalence on the whole state.** `FRes.state lo hi gsel tsel r` keeps, besides the
  observation, the memory outside the dead stack range `[lo, hi)` and the values of the
  selected globals, after a return, a trap or an exit. `eqsK` states
  `FRes.state … (A.f …) = FRes.state … (B.g …)`; it implies the equivalence on the
  observations (`FRes.obs_eq_of_state`). The globals of the two builds are matched
  (`prove.global_match`): the stack pointer, globals exported under one name, the others
  in order when their number and types agree; a pair whose function sets a global
  without counterpart is not attempted. On a trap or an exit the stack pointer is left
  out when a build may set it: a build with a frame stops with the frame allocated.
- **Corresponding globals start equal.** The statement on the observations tied only
  the stack pointer of the two builds; it now ties every matched global the functions
  read. This is a change of definition (it adds hypotheses), and the results count the
  proved pairs that use it.
- **Address tests in another order.** `1024 + x` and `x + 1024` in the bounds test of
  two builds were two different tests to the case analysis; a leaf where they contradict
  each other is now closed after commutativity rewriting (`w2l_contra_comm`).
- **Two faults found by the full runs.** In the first dev run the comparisons of `funcptr`
  against `wopt-O3` failed in Lean with an unknown identifier: when only the second build
  has a frame and the stack pointer is read, tying the globals renamed its variable after
  the separation hypotheses had named it. Fixed in `28477bc`; the run was stopped and its
  pair phase run again. The
  regression after it (`c2-E2`) found two of workstream D's stack-free summaries lost
  (595 to 593 of 603; `memgrow` with `wopt-O3` went from 27 s to over 10 minutes). The cause
  was in the handed-over code: the constants in addresses were evaluated
  (`BitVec.reduceToNat`, `Nat.reduceAdd`) in the discharger that the summaries share. That
  discharger is D's again; the properties use their own (`w2l_dischc`, `w2l_callc`). The
  side condition `host.indirect = none` is closed by `w2l_hp`, which matches that shape
  syntactically; `assumption` had unified every side condition with the context. The
  whole regression was run again on the fixed commit (`c2-E3`): 10 steps, none failed,
  summaries back to 595 of 603 and 78 of 85, properties as before.
- **The stack-pointer tie was not recorded.** The statement carries it as a comment, but
  the verdicts recorded only the other ties, so the summary said 0 where 323 statements tie
  the stack pointers. Recorded since `38bceed`; the results of `c2-E2-props-dev` and
  `c2-E3-props-dev` were tagged afterwards from the Lean files the runs wrote (no verdict
  changes).
- **Negative controls** for each of these (`bench/controls.py --only equiv`):
  `equiv-state` (a different value stored, a global set to another value, another global
  set, a write before a trap: proved on the observations and not on the whole state; a
  global read against the corresponding one proved, against another one not),
  `equiv-state-sorry-not-counted`, `equiv-indirect` (the same entries written differently
  are proved; an index past the end of the shorter table and another entry are not),
  `equiv-indirect-wrong-table` (the table lemma claims two entries swapped: the kernel
  rejects it, and nothing that depends on it is counted). The last one found two faults
  in the harness, both fixed: an error in the table lemmas did not fail the functions
  that call through the table (they were reported with a summary that rested on an
  admitted lemma; the axiom check still refused their properties), and Lean writes no
  `.olean` for a file with errors, so the comparison imported the one of an earlier run.
  Stale `.olean` files are now removed before every compilation (`check.py`, `prove.py`).

### The numbers (`c2-E3-props-dev`, the final commit; `bench/RESULTS.md`, section E)

Dev split, 355 modules, 1,251 functions. The run on the final commit (`c2-E3-props-dev`)
gives the same counts as `c2-E2-props-dev` on `28477bc` line for line, except that one
`hexenc` pair now ends with an open case instead of running out of time (open 27, not
finished 14; before 26 and 15):

- frame contract: 1,250 of 1,251 functions (the one left is the `wat` module whose function
  reaches an import, about which nothing is assumed);
- loop-free functions: 621 of 623 attempted (not attempted: more than 64 paths, a call to an
  import). For all 621 the summary, the exact trap condition and the fuel bound are derived:
  504 never trap (496 kernel only, 8 with `bv_decide`), for 117 the exact condition under
  which they trap is stated; the fuel bound holds for all 621 (kernel only);
- loops: 104 in scope, 89 proved never to trap, 3 under a computed condition, 12 not proved;
- build pairs without loops: **1,018 of 1,060 proved equivalent (96.0%)**, 732 kernel only and
  286 with `bv_decide`. 24 of them under a data-segment hypothesis, so 994 (93.8%) without
  one. 2 read a global other than the stack pointer that the statement ties; the stack
  pointers are tied, where only one build has a frame, in 314 (299 of these were proved in
  the baseline run without that tie). On the whole state: 761 of 1,060 (71.8%);
- build pairs with a loop in a build: 1,370, none attempted.

Compared with the baseline (`c2-E-props-dev`): 23 more pairs proved, none lost. 20 are
`funcptr` (calls through the table), 3 are `as_globals` (the tied globals).

The 42 loop-free pairs not proved, by cause (from the open case Lean prints):

| pairs | program, function | cause |
|---|---|---|
| 16 | `funcptr` apply, apply_twice (10) and `switch_dense` classify, opcode_len (6): `zigcc` against the others | a read at a computed index of a table in a data segment, at 1024 in one build and at 16384 in the other. Both segments are offered as hypotheses, but the value at a symbolic index needs a case split over the (bounded) index, which the tactics do not do; a version that did took 8.5 minutes for one pair and was dropped (see "Dead ends") |
| 2 | `as_funcref` apply, twice | the function references are kept in memory at different addresses in the two builds (read at 96 in one), so the two functions read different cells: not equivalent as stated |
| 5 | `hexenc` hex_decode_byte: `clang-O0` against the others | against 4 of the others Lean does not finish in 15 minutes (about 6 GB each); against `wopt-O3` it finishes with an open case, not analysed further |
| 5 | `utf8` utf8_encode against `wopt-O3` | Lean does not finish (heartbeat limit in `whnf`) |
| 5 | `memgrow` grow_and_touch against `wopt-O3` | Lean does not finish (heartbeat limit) |
| 4 | `memgrow` grow_and_touch, `clang-O0` against the others | an open case: `(pages << 16) + 16` does not overflow, which the tactics do not derive |
| 2 | `globals_state` bump, next_id: `wopt-O3` against `zigcc` | a static variable at 1024 in one build and 16384 in the other: not equivalent as stated |
| 1 | `as_memory` peek16 | an open case on a sign extension of a 16-bit load; not analysed further |
| 1 | `z_loops` sum_to, ReleaseFast against ReleaseSmall | `n(n-1)/2 + n` against `(n+1)n/2` in 64-bit multiplication: true, beyond the SAT solver in 20 s |
| 1 | `as_switch` tokenKind | not attempted: more than 64 paths |

On the whole state, 257 of the pairs proved on the observations are not proved: 245 of them
are a `wopt-O3` build against another. `wasm-opt -O3` of the unoptimised build turned the
stack pointer into a constant and leaves the frame's stores at fixed addresses (17,400 and
so on): that build writes memory the other builds do not, so the pairs are equivalent on
the observations only, as they should be. The other 12: `globals_state` bump and next_id,
`zigcc` against clang (8; the static variable is at 16384 and at 1024, and the observations
agree only under the data-segment hypothesis that it still has its initial value), and
`utf8` utf8_encode, `clang-O0` against the others (4; an open case, not analysed further).

### Held-out split, first touch (`c2-E3-props-heldout`, logged)

85 modules, 235 functions: frame contract 235 of 235; all 85 loop-free functions attempted,
with summary, exact trap condition (52 never trap, 33 trap under the stated condition) and
fuel bound; loops 13 of 15 proved never to trap. Build pairs without loops: **126 of 141
proved equivalent (89.4%)**, 114 kernel only, 12 with `bv_decide`, none under a data-segment
hypothesis; 96 also on the whole state. Below the 95% target, and below dev (96.0%).

All 15 open pairs are `wopt-O3` against another build, in `outparams` divmod and swap_if and
`trap_paths` checked_index: functions that store through a pointer argument. The `wopt-O3`
build has its frame at fixed addresses (17,392 to 17,404), and the open case shows it reading
a value back from that frame after the store through the pointer. A caller that passes a
pointer into that slot sees different results from the two builds, so the statements are
false as written; the separation hypothesis that would exclude such pointers is generated
for frames below the stack pointer and not for a frame at fixed addresses. Nothing was
changed after the run.

### Not done in E

- Equivalence of functions with loops: 1,370 dev build pairs have a loop in a build and none
  is attempted. Termination bounds for loops; summaries and exact trap conditions for
  functions with loops; loops that are nested or use the memory (331 + 86 loop functions of
  the dev split are out of scope for that reason); recursion; calls to imports.
- A relation between two memories: two builds that keep the same data at different
  addresses (a static variable at 1024 and at 16384, a table of function pointers or a
  lookup table in a data segment at different addresses) are compared over one memory, so
  such pairs are proved only where the data segments, as hypotheses, decide every read.
  A read at a symbolic index of such a segment is not decided (16 dev pairs).
- Scratch memory: a build whose frame was turned into fixed addresses by `wasm-opt` is
  equivalent on the observations only; a statement that leaves such an area out is not
  written, and no separation hypothesis keeps pointer arguments out of it (the 15 open
  held-out pairs).
- The open cases listed above: `hexenc` with the unoptimised build, `memgrow` (an
  overflow fact about `pages << 16`), `utf8` and `memgrow` against `wopt-O3` (heartbeat
  limit), `as_memory` peek16, `z_loops` sum_to (64-bit multiplication), `as_switch`
  tokenKind (more than 64 paths).
- Calls through a table that is imported, managed by the host (`host.indirect`), larger
  than 256 entries, or can reach more than 16 functions or an import.

## Workstream H: what was done

### Two tracks, written and frozen before any of their programs was lifted

- **`rust`** (`bench/tracks/rust`, `wasm32-unknown-unknown`): 36 programs, 245 exported
  functions with test specifications. 20 are `no_std` (arithmetic, bit tricks, slices,
  sorting, enums and traits, fixed point, floats, recursion, checksums, state machines,
  `assert!`); 16 use `std` and therefore the allocator, `String`, `Vec`, `Box`, `Rc`,
  `dyn`, `HashMap`/`BTreeMap`, formatting, parsing, iterators, error types and the panic
  machinery. Five builds each: `rustc` at `-O0` with debug assertions and overflow
  checks, `-O1`, `-O3`, `-Os` with LTO, and `wasm-opt -O3` of the `-O0` build.
  180 modules, 1,225 items; 29 programs dev, 7 held-out by the salted hash.
- **`rustwasi`** (`bench/tracks/rustwasi`, `wasm32-wasip1`): 20 command-line programs
  with 171 cases (arguments, environment, standard input, files): allocator stress,
  every kind of panic and a panic hook, drop order, `Rc` graphs, a big-integer
  calculator, an interpreter, sorting, text tables, word counts, exit codes. Three builds
  each. 60 modules, 513 items; 16 programs dev, 4 held-out. Node and wasmtime agreed on
  every case before the freeze.
- **Out of distribution**: 11 binaries compiled from Rust by other people and published
  in npm packages, chosen before any was lifted by a written rule applied to a list of
  package names fixed in advance (built by rustc, valid without SIMD, threads and
  reference types, at most 512 KB) and pinned by hash in `bench/tracks/rust/ood.json`.

### What had to change

Nothing in the lifter or the semantics was changed for Rust: every instruction rustc
emits at these settings was already covered. Two things in the tooling did:

- **`memory.grow` in the compiled interpreter.** `too_large` in `s_alloc` asks the
  allocator for 2 GB, V8 grants it, and the runner was killed for lack of memory:
  `Mem.grow` appends `ByteArray.mk (Array.replicate n 0)`, and compiled Lean builds the
  boxed array first, eight times the size of the pages. `Direct.lean` now appends zero
  pages one at a time (`growD`, with `growD_eq`: it is `Mem.grow`); the trusted definition
  is unchanged. Growing by 256 MB went from 2,319 MB and 1.6 s to 655 MB and 0.5 s.
  `bench/inplace.py` has the case.
- **A run limit as an option** (`bench/wasi.py --run-timeout`). One item of the dev split
  of `rustwasi` (`w_alloc_stress`, the unoptimised build, 3,000 rounds) needs about 190 s
  on the model and the track allows 120 s. It agrees with both runtimes when given the
  time (`c2-H-rustwasi-dev-01-slow`). The number within the limit is the one reported.
  The cause is the interpreter's speed on unoptimised Rust (the optimised build of the
  same program takes 8 s, wasmtime 0.2 s), not a wrong value.

Decision recorded: the held-out split of `rustwasi` was touched with dev at 407 of 408
within the limit, because the one missing item is a time limit and not a disagreement.

### Allocator and panic paths

They are in both tracks and pass: `s_alloc` (allocation, reallocation, a request the
allocator must refuse), `s_panic` and `w_panic_kinds` (index and slice out of range, division
by zero, overflow with checks on, failed `unwrap` and `expect`, a `RefCell` borrowed twice,
explicit `panic!`, `assert!`, `unreachable!`, `todo!`),
`w_panic_hook`, `w_drop_order`. A panic on these targets ends in `unreachable`; the model
traps where V8, Node and wasmtime trap, with the same output before it. Frame contracts
hold for every function of both tracks (for the WASI track: for every host that
satisfies the interface contract).

### Rust property protocol

The initial local development smoke test found that rustc embeds the checkout
path in panic messages. In a longer checkout 145 of 180 modules changed size.
No held-out property was evaluated. The Rust builder now remaps that prefix to
`/home/user/w2l-H`. The full rebuild with rustc 1.97.0 and the locked optimizer
matches all 180 manifest entries, including sizes. The original manifest did
not record binary hashes. Each new property shard records them.

`bench/rust_shards.py` partitions a split by program and balances by total
module size. All five builds of a program run together. Each worker uses
`prove_run.py -j 2 --resume`, the original 4,000,000 simp steps and 900 s timeout,
and `bench/watch_rust.sh` (7,000,000 kB of resident memory per Lean process).
There are 16 independent dev jobs, followed by 4 held-out jobs on clean
checkouts. Collect with `python3 bench/rust_shards.py collect SPLIT DIR`, where
DIR contains the extracted artifacts in separate subdirectories. The collector
checks shard membership, common commit, every module and export pair, and
preserves the held-out log lines. No pickle files move between workers.

The module check now requires clean equation and decode audits before
reporting any properties or counting frame contracts. Tree and observation
summaries also print their axioms. Comparisons keep their tied-global
hypotheses local to the worker. A Lean process stopped by a signal no longer
contributes a prefix of verdicts. An ordinary elaboration error can still
leave useful theorems for other functions. A second compilation omits failed
functions and their transitive callers solely to produce an importable file.
The original verdicts stand. Controls exercise an unused extra axiom and a
deliberately broken summary alongside unaffected comparisons.

### Rust property results and rechecks

[Section H](bench/RESULTS.md#h-rust-wasm32-unknown-unknown-and-wasm32-wasip1-allocator-and-panic-paths)
reports the complete dev run (`eaa95b6`) and the first held-out evaluation
(`49384e7`). Every binary digest matched the independent build. The 145 dev
and 35 held-out modules yielded 10,841 and 2,179 frame contracts. The prover
derived 2,396 / 2,772 attempted dev summaries and 600 / 606 held-out. It
proved observational equivalence on 299 / 536 and 82 / 141 loop-free pairs.
Whole-state proofs cover 299 and 88. The six additional proofs concern
`s_num` and were obtained by the distinct whole-state tactic.

The dev watchdog stopped four property files and five build comparisons.
One additional property file timed out. No held-out process was stopped.
On six separate dev-only probes, neither raising memory to 11,000,000 kB
for the four property files nor doubling the step limit on two O0 examples
improved the summary, trap or bound counts. The controls and regression
remained at the original limits. All 13 steps in `c2-H3` passed.

For a new run, use the Rust properties workflow with either split. Extract
each artifact into its own directory, collect with `python3 bench/rust_shards.py
collect SPLIT DIR --name rust-SPLIT-RUN_ID`, and run `python3 bench/rust_report.py
SPLIT --name rust-SPLIT-RUN_ID`. Run `python3 bench/test_rust_report.py` for
controls covering invalid proof metadata, missing shards and reused results.

### Not done in H

- The benchmarks do not establish adherence to a Rust source specification.
  The proof commands cover the compiled Wasm on the plain Rust track.
  The Rust WASI track has lifting, frame and runtime checks only.
- No equivalence proof was attempted for 1,454 dev or 319 held-out pairs
  in the looping category. The remaining loop-free gaps and their causes
  are in section H of `bench/RESULTS.md`.
- Custom allocation failure handlers, unwinding and `wasm32-wasip2` are
  outside the scope of these tests.
- The Rust allocator may reuse the area at `__heap_base` where the harness
  initialized input buffers. Both executions start with those bytes.
- One unoptimized Rust WASI case required more than the 120 s limit.

## Workstream I: what was done

### The command line

`wasm2lean` (`python3 -m wasm2lean`, or the `wasm2lean` command after `pip install -e .`;
`pyproject.toml`): `lift`, `check`, `link`, `wasi-run`, `prove`, `equiv`, `lean`,
`--version`. Every command exits with 0 when what was asked for holds, 1 when it does not
(the output says what and why), 2 for a usage error; `wasi-run` returns the program's
exit status.

- `prove no-trap|terminates|frame|all` takes one function, several (`FUNC,FUNC`) or
  `--exports`, and ends with a table. Every answer is a sentence that names the theorem,
  says for what it holds, and gives its axioms; "not proved" and "not attempted" are
  different answers, and a theorem that needed `bv_decide` says so.
- `equiv` prints one line per exported function, a second line for the whole-state
  theorem, and at the end the statement in words with its limits.
- `lean FILE` checks a file of the user's own theorems and reports the axioms
  of declarations named by `#print axioms`. It also fails on Lean warnings
  about admitted declarations, even without an explicit axiom print.
- `check` requires full coverage in the requested scope. Its JSON report
  records the scope, partial functions and audit. A successful check writes
  an importable root even for a single-file module. Reusing a directory
  after a failed check cannot leave the earlier root available. External
  output directories use the same pinned Lean toolchain as the project.

### Tutorial

`docs/TUTORIAL.md`: from a C file of six functions to kernel-checked theorems about the
binary: certify, one property, every property of every export, two builds equivalent,
theorems of one's own (`docs/tutorial/Properties.lean`). `docs/tutorial/run.sh` replays
every command and checks that the output says what the tutorial says; it runs in CI, so
the tutorial cannot drift from the tools. Step 5 was updated when workstream E added the
whole-state equivalence.

### CI

`bench/ci.sh` is the fast subset of the regression, and `.github/workflows/ci.yml` runs it
on every push and pull request: the Python sources compile, the Lean library and the four
runners build, the in-place memory test, the trap-state tests against Node and wasmtime,
the official core suite in both interpreters, every negative control and stress case,
and the tutorial. Measured on GitHub: 5 min 47 s with a warm build cache (commit
`e610168`, E and H merged in). `wasm-tools` and `wasmtime` are release binaries fetched
at CI time by `tools/fetch_ci_tools.sh`, never committed; clang and lld come from the
runner's packages, wabt and binaryen from npm. The manual workflows cover the
full regression, Rust properties, large binaries and independent checking.

The regression checks now reject missing counts, shortened denominators and
a passing linked subset printed after a failing full suite. Enforcing six
live runners caught a missing Wasmtime Python binding in the fast workflow.
The CLI test also found that elan could lose the toolchain selection outside
the project directory. Both fixes passed the complete fast suite in
[CI](https://github.com/ANRGUSC/wasm2lean/actions/runs/50581080358).

### Integration regression

The [preliminary run](bench/results/c2-I-regression/REGRESSION.md) on
`ad05520`, [Rust evidence merge](bench/results/full-50584470611-regression/REGRESSION.md)
on `a0bc07b` and [final H merge](bench/results/full-50593723134-regression/REGRESSION.md)
on `72bc76b` each exercised all 31 steps. Each run used 17 isolated jobs
with the same step commands, logged every held-out repeat and passed 30 steps.
The strict held-out
WASI step still requires 62 / 62. It reported 58 / 62, with the same four
`c_stat` directory-size disagreements as in F. The official WASI suite again
certified all 72 and matched both reference runtimes on 40.

After verifying the artifact digests, we recomputed each verdict from the
logs. The [final comparison](bench/results/full-50593723134-regression/comparison.txt)
also checked 62,064 individual verdicts over 20,688 items against the frozen
runs. The first and last checks had no changes. The second gained one runtime
agreement on the `long` case of `w_alloc_stress` at `rustc-O0` under the same
120-second limit. No other verdict changed. The original denominator and
first-touch figures stand. All three runs retain their step logs. The
last two include per-item JSON. See [section I](bench/RESULTS.md#regression-and-ci)
for the manifest differences, timing and replay commands.

H commit `16ce96b` separates the hypotheses and results of the observation
and state proofs. We compared the two post-merge property reports by build
IDs and export name. All 2,430 development and 491 held-out pairs retained
their proof statuses, axiom sets, theorem names, named hypotheses and counts
of separation hypotheses. The whole-state reports now identify the paired
globals for 1,032 development and 137 held-out comparisons. The two negative
tests exercise one-sided successes in both directions.

The tutorial now checks the exit status for both a comparison with two
unattempted loops and a comparison restricted to two proved exports.
We also installed the editable CLI in a new environment and replayed
the certification, property and theorem commands outside the checkout.

### Independent proof checks

At `d0fb589`, Lean checked the tutorial and the 1,276,455-byte development
module `large_1m_a`. The latter has 7,742 functions and 54,036 equations.
Its hash matches a separate build. In [the independent run](https://github.com/ANRGUSC/wasm2lean/actions/runs/50579155360),
nanoda rechecked 189,912 declarations for the tutorial and 476,639 for
the larger environment. Both returned 0, with a pretty-printer warning
about displaying axioms and no type-checking errors. Earlier independent
runs on 64 KB and 256 KB modules are in `c2-C3-nanoda-large`.

Both negative controls now require an explicit diagnostic naming the
unpermitted dependency in the injected declaration. Both were rejected
as expected. Timeout, signal, export error and unrelated failure do not
satisfy these controls. See `bench/results/c2-I-nanoda-*` for the reports.
All checks use the same definitions of Wasm.

### Not done in I

- No package on PyPI or published Lean build cache. Run `lake build` in `lean/`.
- The Python modules have no stable library API.
- Routine CI covers the fast subset. The long regression remains opt-in.

## C follow-up: the large-modules track, its held-out split, scaling

**Dev split, the last modules** (`c2-C2-large-dev`, commit `c92b04c`, one Lean process at a
time): all 8 modules, 15,586 of 15,586 items lifted, certified and agreeing with V8,
including the two modules of 1.28 and 1.29 MB (514,004 and 519,087 instructions, 5,407 and
5,330 items, 80 minutes each, 5.0 GB per process at most).

**Held-out split, first touch** (`c2-C2-large-heldout`, same commit, logged): 2 of 2
modules, 3,359 of 3,359 items.

**Why the cost per instruction doubled at 1 MB.** Lean CPU time per instruction went from
4.7 ms (64 KB) to 9.3 ms (1.28 MB). Per file: the decode files (`C<k>`) take 15 to 16 s
at every size; the equation files (`F<k>`) took 27 s at 64 KB, 48 s at 512 KB and 80 s at
1 MB for files of about the same size. Measured on `large_1m_a`: 20 evaluations of
`module.funcs[i]?` take 0.9 s at `i = 10` (mostly loading the module), 8.6 s at
`i = 3,800` and 17.8 s at `i = 7,600`, so one lookup costs about 0.1 ms per cell walked
through the chain of groups `funcs.l0 ++ funcs.tl1 ++ …`. Every function's entry equation
(`invoke_succ`) did one such lookup at its own index: quadratic in the number of
functions, by that rate about 3,300 s of the 4,800 s of `large_1m_a` (an estimate from the
rate, not a separate measurement).
The fix (commit `3e62107`): the module file proves for every group
`funcs.atJ : module.funcs.drop n = funcs.tlJ` from the one before (`drop_append_step`,
one evaluation of a group's length), and `invoke_succ_at` finds a function inside its
own group (`getElem?_of_drop`), so a lookup walks at most one group. One equation file of
`large_1m_a`: 92 s before, 42 s after. Nothing trusted changes.

**Rerun with the fix (`c2-C3-large-dev`).** All eight modules again pass
15,586 / 15,586 items. The exported item sets, vectors, trap counts, equation
counts, byte sizes and instruction counts are unchanged. There is one extra
lookup lemma per group (up to 32 functions and 8,192 bytes of code). A local
rebuild reproduced each group count, including 243 for each 1 MB module.

The single-process rerun of `large_1m_a` took 2,865 s of Lean wall time,
down from 4,798 s. The last module, `large_1m_b`, was checked on an Ubuntu
24.04 GitHub runner at `128831e` with the other seven rows resumed from
their committed checkpoints. All 5,330 exports passed in 1,819 s of Lean
wall time. The 2,406 s wall time in the summary covers only the resumed
invocation, including differential testing. The per-module times cover
the entire track. The two machines differ, so the last row alone does
not isolate the speedup from the lookup change.

**One function too large for one file** (commit `4a7532f`). The first attempt at the
out-of-distribution set stopped inside `tree_sitter` (212 KB of wasm): Lean ran out of memory
on `F9.lean`, which holds one function, the lexer (2,088 node functions, 766 segment lemmas,
857 equations; 9.8 MB of Lean). Files are cut by bytes of wasm code per batch of functions, and
one function is never cut. Compiled in pieces: the node functions alone take 12 s and 2.2 GB;
400 segment lemmas 26 s and 2.6 GB; the same 400 lemmas in the file of the node functions 40 s
and 3.4 GB; the whole file grows by about 45 MB a second and passes 6 GB after 90 s (stopped
there; the first attempt reached 10.9 GB). Lean keeps 3 to 5 MB per equation of such a function
until the end of the file. A batch whose Lean text exceeds 3 MB is now written as `F<k>` (node
functions and frame contracts) and `F<k>_<j>` (segment lemmas and equations, at most 2 MB
each, importing the earlier files whose lemmas their proofs name). The lexer: six files, 94 s in
all, 2.6 GB at most. Modules without such a function are written exactly as before (the large
dev and held-out modules, the corpus, the tracks). Negative controls `split-eqs-unmodified`
and `split-eqs-wrong-value` (`c2-C4-split-controls`): the equations of a small module forced
into files of their own are accepted, a constant changed in a segment lemma in such a file is
rejected at that lemma. `tree_sitter` was used to find this, so its number below is not a first
touch (recorded in `HELDOUT_TOUCHES.log`).


**Third-party results.** At `128831e` the nine modules produced kernel
certificates for 13,537 / 13,548 functions. All remaining gaps were in
Rollup (six externref signatures, five partial functions). The seven new
modules account for 12,311 of 12,322. The repeats are Brotli and Tree-sitter.
The 2.48 MB resvg binary certified all 1,433 functions. The single-process
timings, peak RSS and series labels are in section C of `bench/RESULTS.md`.
The plot separates the final generated measurement taken on another runner
and marks partial coverage explicitly.

## Dead ends

- **Decode certificate as nested byte-list functions with one flat `bytes_eq`** (commit
  `06df12e`, superseded). Each function body was its own `List Nat` definition and a
  final theorem identified the concatenation with the file. The final equality is one
  kernel comparison over the whole file: about 50 µs and 25 to 50 KB of kernel memory
  per byte, so 1 MB needs tens of GB. Byte ranges of a single blob avoid the comparison
  altogether.
- **One big numeral for the file.** Lean's numeral parser is quadratic in the length of
  the literal; a 48 KB literal already takes seconds. 256-byte numerals in a tree cost
  nothing measurable.
- **Auditing each theorem separately.** `collectAxioms` per theorem made the audit
  quadratic in the number of theorems (minutes at 20,000 theorems). One traversal over
  all of them is linear.
- **`krfl%` as plain `Eq.refl rhs`.** The elaborator's `ensureHasType` then runs its own
  definitional-equality check on the leaf (slow, and not the kernel). Wrapping the term
  in `@id (lhs = rhs) (Eq.refl rhs)` leaves the elaborator nothing to unify.
- **Expecting downstream errors from a tampered leaf** in the negative controls. Because
  of the axiom fallback described above, only the tampered declaration itself errors;
  the controls now expect that error plus a tainted audit.
- **Enumerating a bounded index to read a table in a data segment** (workstream E, not
  committed). A tactic that found index terms in the addresses of reads, proved a bound
  for them with `bv_decide` and split into one case per value, so that each read became a
  constant address the data-segment hypothesis decides. It was meant for the `funcptr` and
  `switch_dense` pairs whose tables are at different addresses; one pair took 8.5 minutes,
  and errors inside the nested tactic blocks were turned into `sorry` rather than failures
  (caught by counting error messages). Dropped before a full run; those 16 pairs stay open.

## Issue #6 and the WASI host (December 26)

- **Second model instead of a changed one.** `WasiFull` adds the 12 missing functions,
  links, times and access modes on top of `Wasi`. `Wasi.lean` is untouched because the `cat`
  proof names it and takes hours to check. `WasiFull.invoke_base` proves that the second
  model with `rich` off runs every program of the first identically, whatever the outcome.
- **The mutation test of the trap regression was broken** and nobody saw it, since CI did not
  run it: `Spec.lean` imports `SoundnessLink.lean`, whose proofs fail on 5 of the 13 wrong
  semantics. The mutants are now built from a copy without those proofs, and CI runs them.
- **What a random test found** that the official suite does not: the order of errors in
  `path_link` and `path_rename` when a path ends with a slash. `bench/wasi_fuzz.py` counts
  only calls on which both runtimes agree.
- **Node 22 can hang.** `path_filestat_set_times` with a time asked to be both the argument
  and now returns `EINVAL` with a lock held; the next call on that directory never returns.
- Not done: see the end of `docs/WASI_SEMANTICS.md`.
