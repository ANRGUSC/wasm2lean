# Campaign 2 log

Working notes for the second wasm2lean campaign: plan, decisions, dead ends and the
status of each workstream. It is written so that the work can be resumed in a new
session by reading this file and `git log`. Newest status is at the top of each section.

Baseline: commit `b173ad4` (campaign 1). Campaign brief: see the pull request
descriptions; the axis table is repeated in `bench/RESULTS.md`.

## Status per workstream

| | Workstream | Branch | State |
|---|---|---|---|
| A | Conformance (spec suite, CPS = direct style) | `campaign2/A-conformance` | in progress |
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

## Baseline re-measured on this machine

(filled in below as runs finish)

## Dead ends

(none yet)
