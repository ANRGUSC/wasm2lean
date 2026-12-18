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
| C | Scale (modular checking, split decode certificate, 1 MB) | | not started |
| D | Memory (lemma library, frame contracts, typed views) | | not started |
| B | Floats | | not started |
| F | Host and WASI preview 1 | | not started |
| G | Several modules (linking) | | not started |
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

## Dead ends

(none yet)
