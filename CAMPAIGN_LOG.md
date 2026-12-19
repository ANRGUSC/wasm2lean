# Campaign 2 log

Working notes for the second wasm2lean campaign: plan, decisions, dead ends and the
status of each workstream. It is written so that the work can be resumed in a new
session by reading this file and `git log`. Newest status is at the top of each section.

Baseline: commit `b173ad4` (campaign 1). Campaign brief: see the pull request
descriptions; the axis table is repeated in `bench/RESULTS.md`.

## Status per workstream

| | Workstream | Branch | State |
|---|---|---|---|
| A | Conformance (spec suite, CPS = direct style) | `campaign2/A-conformance` | pull request open; validator for `assert_invalid` deferred (see Decisions) |
| C | Scale (modular checking, byte-range decode certificate, parallel files, 1 MB) | `campaign2/C-scale` | certificate, checker and controls done; a 1,056,860-byte third-party module certified; large-modules track frozen and running; scaling report and pull request pending |
| D | Memory (lemma library, frame contracts, stack-free summaries, typed views) | `campaign2/D-memory` (on top of C) | done, pull request open. Regression green (`c2-D-*`). Frame contracts 99.92% dev, 100% held-out, 98.83% third-party, 62% fuzz (imports). Summaries: dev 595/603 attempted, held-out first touch 78/85. Not done: summaries for loops, recursion, indirect calls, calls to imports; separation for addresses that depend on loaded values; `memory.copy`/`fill` rules in the summary simp set |
| B | Floats (all f32/f64 instructions, conversions, NaN choice) | `campaign2/B-floats` (on top of D) | done, pull request open. Spec suite 27,177 pass / 0 fail in both interpreters (12,751 more than before floats). Floats track: dev 1049/1049, held-out first touch 266/266, out of distribution (10 published modules) 2,542 of 2,543 functions at first touch. Regression green (`c2-B-*`). Not done: nothing is proved about NaN payloads beyond what the oracle model says; the 4 `v128` functions and the externref table instructions stay without semantics |
| F | Host and WASI preview 1 | | not started |
| G | Several modules (linking) | `campaign2/G-linking` (on top of F) | pull request open. Linking semantics, link certificates, multi-module track (held-out first touch 73 / 73, dev 253 / 261), official suite on the linking semantics 27,590 / 0, trap state across instances corrected for issue #6 with 13 of 13 mutants killed. See "Workstream G" below for what is not done |
| E | Push-button properties | | not started |
| H | Rust track | | not started |
| I | Use (CLI, tutorial, CI) | | not started |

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
