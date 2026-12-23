# wasm2lean campaign 2: one prompt

> **Status, 23 December 2026.** This prompt was written against commit `b173ad4` and is
> kept as a record. Its workstreams A to I were carried out as Campaign 2 and extended in
> Campaigns 3 and 4: see [CAMPAIGN_LOG.md](CAMPAIGN_LOG.md),
> [bench/RESULTS.md](bench/RESULTS.md) and [bench/CAMPAIGN3.md](bench/CAMPAIGN3.md) for what
> was achieved, and "Not done" in the results for what remains. The baseline figures below
> describe the project before that work.

You are continuing wasm2lean (github.com/ANRGUSC/wasm2lean, BSD 3-Clause). Read
`README.md` and `bench/RESULTS.md` first, then the code. This prompt tells you what to
build, how to measure it, and what must never break.

## Where things stand

wasm2lean lifts a `.wasm` module to Lean 4: per function, tail-form equations over typed
bit-vectors, each closed by `kernel_rfl` against a continuation-passing reference
semantics, plus `decode bytes = some module`. Baseline at commit `b173ad4`:

- Integer core only. Floats, SIMD, threads decode but have no semantics.
- One module at a time. Imports are an opaque `Host` function. No WASI, no linking.
- Corpus 111 programs / 440 modules / 1,361 exported functions: 100% lifted, certified,
  agreeing with V8. Third-party: 423 of 427 functions; largest module 48 KB.
- No memory lemmas, no automatic properties. Two hand-written showcase proofs.
- Semantics tested only by differential testing (25,532 vectors), never against the
  official spec test suite.

## Mission

Raise capability by roughly an order of magnitude on every axis below, in one campaign.
Do all workstreams. Where one cannot be finished, land what is sound and report exactly
what is missing; do not skip a workstream silently.

| Axis | Now | Target |
|---|---|---|
| Module size certified | 48 KB | at least 1 MB, check time linear in instructions |
| Instruction coverage | integer core | plus all f32/f64 instructions and conversions |
| Conformance evidence | 25K vectors vs V8 | official core spec test suite, per-file pass table |
| Benchmark items | 1,361 | at least 10,000 across the tracks below |
| Automatic properties | none | frame contract, trap-freedom, termination bound, build equivalence |
| Host | opaque function | WASI preview 1 model, run and proved against |
| Modules | one | linked programs of several modules |

## Invariants (hold at every commit on `main`)

1. Every lifting certificate is decided by the Lean kernel. No `sorry`. Equations use only
   `propext`, `Classical.choice`, `Quot.sound`; `#w2l_audit` enforces this.
2. The Python lifter stays untrusted: a lifter bug must yield a rejected file, never an
   accepted wrong one. Keep the negative controls and add one per new feature.
3. The existing dev and held-out splits stay at 100%. They are now regression sets.
4. Any proof that uses `native_decide` or `bv_decide` is reported with its axioms and never
   counted as kernel-only.
5. The trusted definitions (`Basic`, `Numeric`, `Memory`, `Semantics`, `Decode`) change only
   with a differential-test and spec-suite run before and after.

## What the first campaign learned (do not relearn it)

- The kernel will try to decide a symbolic bit-vector test by unary arithmetic. Every
  primitive that inspects a symbolic value must go through `sealv`.
- Unfolding order decides everything. Node functions carry reducibility hint `opaque`
  (`defnode`) and `kernel_rfl` unfolds the left side once; otherwise both sides run out of
  phase and backtrack exponentially on repetitive code.
- Share values with `let`. Keep the interpreter's instruction match outermost with closed
  alternatives. Never build left-nested `++` chains for the kernel.
- Known scaling limit: when checking a node, the kernel runs through the code of every
  join it jumps to until the next stuck primitive, so long straight-line arithmetic is
  re-executed. The planned fix is modular: prove each node against abstract join
  continuations, compose with a generic append lemma.
- The decode certificate costs about 0.1 MB of kernel memory per byte. Split it per
  function and per section.
- Lean 4.37.1 notes: `seal` is a keyword; set `Elab.async false` for big files;
  `deriving DecidableEq` works on the mutual AST; `leanchecker` replays the oleans.
- Stress cases to rerun after any semantics or tactic change: a loop unrolled 40 times
  with a Fibonacci-shaped data flow, and `br_if` on `x + (-1)`.

## Workstreams

**A. Conformance.** Run the official WebAssembly core test suite through the Lean runner
(`assert_return`, `assert_trap`, `assert_invalid` where a validator exists). Publish a
per-file table and a justified skip list. Fix every divergence. Then state and prove, once,
that the continuation-passing interpreter equals a direct-style one; treat a bridge to an
independent Lean semantics (lean-wasm or Talos) as a stretch goal.

**B. Floats.** Give all f32/f64 instructions a semantics, including conversions and
saturating truncation. Decide and document how NaN payload nondeterminism is modelled.
Fuzz vectors must no longer be skipped.

**C. Scale.** Make checking linear (the modular scheme above), make the decode certificate
kernel-only at any size, split output into several files checked in parallel with shared
oleans. Certify at least one module over 1 MB. Report seconds and megabytes per thousand
instructions, with a plot.

**D. Memory.** A lemma library for `Mem` (read over write, disjoint writes, bounds, size).
Per function, generated and proved automatically: a frame contract (stack pointer restored,
memory outside the frame and declared output regions unchanged) and a stack-free summary
that reads like the optimised build. Add typed views (`[u8]` or `[i32]` at pointer and
length, C structs) so that specifications mention values, not addresses.

**E. Push-button properties.** Commands that need no hand-written Lean:
`wasm2lean prove no-trap|frame|terminates FUNC`, and `wasm2lean equiv a.wasm b.wasm`.
Equivalence must cover every pair of builds of the same source in the corpus and
`wasm-opt` before and after. Report loop-free and looping functions separately; when a
proof fails, emit the residual goal.

**F. Host and WASI.** Replace the opaque host by an interface with explicit state (file
descriptors, clocks and randomness as oracle streams, arguments, environment) and an
ordered event trace. Implement WASI preview 1 for the calls real programs make
(`fd_read/write/seek/close`, `fd_fdstat_get`, `fd_prestat_*`, `path_open`, `args_*`,
`environ_*`, `clock_time_get`, `random_get`, `proc_exit`, at least). Each import gets a
proved contract: which guest memory it may touch and how the host state changes. Deliver:

- `wasm2lean wasi-run prog.wasm -- args`: runs under the Lean model and prints the trace;
- a differential harness against two reference runtimes (Node's `node:wasi`, wasmtime);
- a host-interaction report per export: which imports are reachable, with theorems for
  "never calls X" and "every pointer passed to the host is in bounds";
- theorems of the form "for every host satisfying the contracts", and against the model.

**G. Several modules.** A linking semantics: instances, imports bound to another
instance's exports (functions, memories, tables, globals), start order, cross-instance
`call_indirect`, re-entrancy. Lift each module once; a link certificate replaces an import
by the exporting module's summary. The Component Model and WASI 0.2/0.3 are the stretch
goal: design the interfaces so that the canonical ABI can be added without changing them.

**H. Rust and real code.** A Rust track (`wasm32-unknown-unknown`, `wasm32-wasip1`) with
allocator and panic paths. If the target cannot be installed, use published third-party
Rust binaries and say so.

**I. Use.** Stable CLI, readable output (function names from the name section, simplified
conditions), a tutorial that takes a newcomer from a C file to a proved property, and CI
that runs a fast subset on every push.

## Benchmark method

- For each new track (floats, WASI, multi-module, Rust, properties, large modules) write
  the programs first, then freeze an 80/20 split by salted hash over programs, before any
  development on that track. Commit the split file.
- Develop on the 80%. Touch the 20% only when dev is at target; log every run with its
  commit, as `bench/results/HELDOUT_TOUCHES.log` does now. Report the first-touch number
  even if it is bad, and report later numbers separately.
- Keep an out-of-distribution set per track from public registries (not written or
  compiled by you), also reported first-touch.
- Extend the fuzzer to floats and to linked modules.
- Targets: 100% lifted and certified on every corpus track; at least 95% of functions with
  an automatic frame contract; at least 95% of loop-free build pairs proved equivalent; at
  least 40 WASI programs and 30 multi-module programs agreeing with the reference runtimes.

## Order and blockers

A first (everything inherits the semantics), then C and D in parallel, then B, F, G, then
E, H, I. Write `CAMPAIGN_LOG.md` in the repo from the first hour: plan, decisions,
dead ends, current status per workstream, so that work can resume in a new session.
If a toolchain or host is unreachable, record it, use the best substitute, continue.
Ask the maintainer only for decisions that cannot be undone or that change the trusted
definitions' meaning; otherwise choose, record the choice, and proceed.

## Working rules

- Branch from `main`; one pull request per workstream; each passes the full regression
  (existing splits, stress cases, negative controls, spec suite once it exists).
- Never weaken a metric to make a number rise. If a definition changes, say so next to
  the number.
- Do not vendor third-party binaries or build output; provide fetch scripts.

## Final report

`bench/RESULTS.md` with one table per track (dev, held-out first touch, out of
distribution), the axis table above with achieved values, the list of what is trusted,
and a section titled "Not done" that is complete.
