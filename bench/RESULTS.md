# Benchmark results

All runs: Lean 4.37.1, 2 cores, 7 GB RAM. Raw data is in `bench/results/<run>/results.json`.

Commit ids below refer to this repository. The development history was rewritten once
before publication to drop vendored build artefacts (`node_modules`, `.lake`) and the
third-party binaries; source files and their order are unchanged. The run log
`bench/results/HELDOUT_TOUCHES.log` keeps the original ids and records the mapping.

## Corpus split (the 80/20 benchmark)

An item is one exported function with a test spec. It passes when it is lifted completely
(it and everything it can call), kernel-certified (decode certificate plus all its
equations accepted, axioms within `propext`, `Classical.choice`, `Quot.sound`), and the
reference semantics agrees with V8 on 16 generated vectors.

| Run | Commit | Modules | Items | Lifted | Certified | Agree with V8 | All three | Lean time |
|---|---|---|---|---|---|---|---|---|
| dev-01 (first full dev run) | 12c2063 | 355 | 1133 | 1133 | 1130 | 1133 | 99.74% | 466 s |
| dev-02 | c2e8af0 | 355 | 1133 | 1133 | 1133 | 1133 | 100% | 429 s |
| **heldout-first-touch** | 2f6f505 | 85 | 228 | 228 | 228 | 228 | **100%** | 102 s |
| dev-03 (after performance refactor) | f4475eb | 355 | 1133 | 1133 | 1133 | 1133 | 100% | 399 s |
| heldout-after-refactor | f4475eb | 85 | 228 | 228 | 228 | 228 | 100% | 97 s |

Totals at f4475eb: 7,853 equations over 71,209 Wasm instructions; 21,776 test vectors,
178 of them traps; no disagreement with V8.

The one dev-01 failure was the elaborator's heartbeat limit on a 650 KB byte-list
literal (a Zig `ReleaseFast` build with debug sections), fixed by writing bytes as
numeric literals and certifying large files without their custom sections.

Per configuration (items passing / items, dev + held-out at f4475eb):

| Family | Configuration | Dev | Held-out |
|---|---|---|---|
| C | clang 18 `-O0` | 158/158 | 32/32 |
| C | clang 18 `-O1` | 158/158 | 32/32 |
| C | clang 18 `-O2` | 158/158 | 32/32 |
| C | clang 18 `-Os -mbulk-memory` | 158/158 | 32/32 |
| C | `zig cc -O2` | 158/158 | 32/32 |
| C | binaryen `wasm-opt -O3` of the `-O0` build | 158/158 | 32/32 |
| Zig | `ReleaseSmall` | 29/29 | 4/4 |
| Zig | `ReleaseFast` | 29/29 | 4/4 |
| AssemblyScript | `asc -O0` | 31/31 | 7/7 |
| AssemblyScript | `asc -O3` | 31/31 | 7/7 |
| WAT | wabt | 65/65 | 14/14 |

Held-out programs: `c/{array_rev, atoi, bubble_sort, hash64, isqrt, leb128, outparams,
ringbuf, selection_sort, sum64, trap_paths, xtea}`, `as/{as_arith, as_primes}`,
`wat/{w_collatz, w_deep_br, w_globals, w_if_else, w_select}`, `zig/{z_static, z_struct}`.

### How to read the held-out number

- The split was frozen before the lifter ran on any corpus module, and the held-out
  modules were not built into Lean files, checked or tested until dev was at 100%.
- The author of the lifter also wrote all 111 programs. Held-out programs are therefore
  the same kind of code as dev programs. The number shows that nothing was tuned to
  individual dev programs; it does not show behaviour on other people's code. The
  third-party section below is the evidence for that.
- After the first touch the pipeline was refactored for speed and memory (prompted by
  the third-party set, not by any held-out failure) and both splits were re-run.

## Fuzzing (development aid, not part of the split)

300 random valid modules from binaryen's `wasm-opt --translate-to-fuzz`
(MVP + sign-ext + multivalue + bulk-memory + mutable-globals), run `fuzz-04`:

- 761 exported functions; every equation of every function reachable from them accepted
  (10,283 equations, 52,887 instructions). These modules use floats freely, so many
  summaries contain `.unsupported` leaves; the equations must still check.
- 4,410 vectors run; 654 hit a float instruction in the Lean semantics and were skipped;
  the other 3,756 agree with V8, 1,086 of them traps.
- 9 modules could not be differentially tested because their start function traps or
  uses floats.

## Third-party binaries (out of distribution)

27 modules shipped inside public npm packages: `hash-wasm` (C, 23 modules),
`es-module-lexer` and `cjs-module-lexer` (C, 3), `source-map` (Rust, 1), `xxhash-wasm`
(hand-written, 1). 427 functions. There are no test specs, so the unit is the function:
lifted completely and kernel-certified. Fetch them with `bench/wild_fetch.py`.

| | Functions certified | Lean time |
|---|---|---|
| First touch (2f6f505) | 274 / 427 (64.2%) | 1,422 s |
| After fixes (f4475eb) | 423 / 427 (99.1%) | 689 s |

First-touch failures were two whole modules:

- `source-map/mappings.wasm` (Rust, 48 KB, 67 functions, 22,784 instructions): all 67
  lifted, but Lean ran out of memory on the decode certificate. Cause: the byte literal
  was a left-nested chain of `++`, quadratic for the kernel. Now a single nested
  `unpackBytes` term; the module certifies in 145 s with the kernel-only certificate.
- `es-module-lexer/lexer.wasm` (86 functions): rejected by the parser because it uses
  SIMD. SIMD, threads and tail-call instructions are now decoded (without semantics);
  82 functions certify, 4 use `v128` values and are not lifted.

Every other module passed at first touch; the fixes made the arithmetic-heavy ones
about 4x faster (for example BLAKE2s 202 s to 53 s). The second row was obtained after
looking at this set, so it is not a held-out number.

| Module | Bytes | Functions | First touch | Lean s | After fixes | Lean s |
|---|---|---|---|---|---|---|
| cjs_module_lexer / lexer | 22369 | 49 | 49 | 61 | 49 | 40 |
| es_module_lexer / lexer | 30420 | 86 | rejected (SIMD) | - | 82 | 84 |
| es_module_lexer / lexer_minimal | 11404 | 49 | 49 | 26 | 49 | 24 |
| hash_wasm / adler32 | 1757 | 6 | 6 | 3 | 6 | 2 |
| hash_wasm / argon2 (a) | 7148 | 5 | 5 | 9 | 5 | 6 |
| hash_wasm / argon2 (b) | 7449 | 9 | 9 | 260 | 9 | 61 |
| hash_wasm / bcrypt | 16165 | 4 | 4 | 26 | 4 | 17 |
| hash_wasm / blake2s | 6731 | 8 | 8 | 202 | 8 | 53 |
| hash_wasm / blake3 | 11564 | 13 | 13 | 122 | 13 | 39 |
| hash_wasm / crc32 | 1183 | 7 | 7 | 2 | 7 | 2 |
| hash_wasm / crc64 | 1182 | 6 | 6 | 2 | 6 | 1 |
| hash_wasm / 13 further digests (index_esm_7 .. 20) | 81,441 total | 101 | 101 | 673 | 101 | 207 |
| hash_wasm / sm3 | 3891 | 7 | 7 | 6 | 7 | 4 |
| source_map / mappings (Rust) | 48526 | 67 | 0 (out of memory) | - | 67 | 145 |
| xxhash_wasm / xxhash | 3105 | 10 | 10 | 6 | 10 | 3 |

## Negative controls

On `lean/Showcase/GcdO2.lean`:

- one bit flipped inside the code section of `bytes`: `decode_eq` rejected by the kernel;
- a wrong value or a wrong argument in an equation: that equation rejected by the kernel;
- one bit flipped inside a custom section: still accepted. The decoder skips custom
  sections, so the certificate does not pin their bytes.

## What the numbers do not cover

- Floats, SIMD, threads, exceptions, GC: outside the semantics.
- Conformance of the semantics to the Wasm specification beyond these tests. The official
  spec test suite was not run.
- Termination: summaries are fuel-indexed.
- Rust-compiled code other than the one third-party module; emscripten output with a
  JavaScript runtime; modules larger than 48 KB.
- An independent kernel. `leanchecker` (a fresh replay through the same kernel) accepts
  the showcase modules; the bundled `lean4lean` could not read these `.olean` files and
  `nanoda` was not run.

## Campaign 2

Campaign 2 results are added below as each workstream lands. Machine: 4 cores, 15 GB RAM,
Lean 4.37.1. The campaign 1 sections above are kept as they were written; the corpus
they describe is now a regression set and is re-run at every workstream
(`bench/results/c2-*`).

### A. Conformance: the official core test suite

Suite: `WebAssembly/spec` at commit `281d7a7` (the Wasm 3.0 suite), 260 `.wast` files,
65,529 commands. Each file is converted with `wasm-tools json-from-wast` and run through
the Lean reference semantics by `lean/Spec.lean` (`bench/spec.py`). The per-file table is
`bench/results/spec-01/SPEC_TABLE.md`.

| Run | Semantics | Pass | Fail | Skipped |
|---|---|---|---|---|
| `spec-00-baseline` | campaign 1 (`b173ad4`) | 13,972 | 685 | 50,872 |
| `spec-01` | after workstream A, direct-style interpreter | 14,426 | 0 | 51,103 |
| `spec-01-cps` | after workstream A, CPS interpreter | 14,426 | 0 | 51,103 |

How a command is counted:

- The semantics claims the feature set `mutable-global, sign-extension, multi-value,
  bulk-memory-opt` (the integer core). `wasm-tools validate --features=-all,<set>` decides
  mechanically whether a module is inside it. Inside the set, every command must pass.
- Outside the set the semantics may refuse: decode failure, the outcome `unsupported`,
  or an instantiation the runner cannot perform. A refusal is a skip with a reason. An
  answer that differs from the expected one is a failure, inside or outside the set.
- After a skipped command, commands on instances that may share state with it are
  skipped too (`dep`).

Skip reasons in `spec-01`: `scope:simd` 24,481; `dep` 18,134 (almost all in the float
files, whose modules have no semantics before workstream B); `novalidator` 2,265
(`assert_invalid`; there is no validator yet); `scope:memory64` 1,996; `text` 1,284
(assertions about the text format); `scope:multi-memory` 891; `scope:gc` 778;
`scope:function-references` 445; `scope:other` 375; `nolink` 158;
`scope:exceptions` 103; `scope:extended-const` 85; `nosem` 74;
`scope:reference-types` 33; `refused` 1.

The 685 failures of the campaign 1 semantics were all in the decoder or in
`call_indirect`: names that are not valid UTF-8 (528), LEB128 strictness, section order
and duplicates, mutability bytes, memory-operation flags, the data count section, too
many locals, element segment kinds, and `call_indirect` through a table that is not
statically known. The trusted definitions were changed to fix them (commit `34d5ed5`);
no certified equation of the corpus changed.

The CPS interpreter that certificates are checked against and the direct-style
interpreter that the executables run are proved equal (`Wasm2Lean.invoke_eq` in
`lean/Wasm2Lean/Direct.lean`, axioms `propext`, `Classical.choice`, `Quot.sound`).

Regression after the trusted-definition change (commit `34d5ed5`):

| Run | Set | Result |
|---|---|---|
| `c2-A-dev` | dev split | 1133 / 1133 items, 18,128 vectors agree with V8 |
| `c2-A-heldout` | held-out split | 228 / 228 items |
| `c2-A-fuzz` | 300 fuzz modules | 761 / 761 exported functions |
| `c2-A-wild` | 27 third-party modules | 423 / 427 functions (the same 4 `v128` functions as before) |
| `c2-A-controls` | 10 negative controls, 4 stress cases | all as expected |

Negative controls (`bench/controls.py`): a flipped code byte, a wrong value, a wrong
argument, a wrong outcome, a duplicated section, a LEB128 number with unused bits set and
a wrong code literal are each rejected by the kernel at the expected theorem; a flipped
byte in a custom section payload and a padded LEB128 number are accepted, as they should
be. Stress cases: a loop unrolled 40 times with Fibonacci-shaped data flow, `br_if` on
`x + (-1)` in 32 and 64 bits, and 30 `if`/`else` diamonds in sequence.

### D. Memory: lemma library, frame contracts, stack-free summaries

Three things are new (details in `CAMPAIGN_LOG.md`, "Workstream D"):

1. A lemma library for `Mem` (`lean/Wasm2Lean/MemCore.lean`, `MemLemmas.lean`):
   read-over-write for every pair of widths, sizes, `grow`, `copy`, `fill`, typed views.
2. A **frame contract per function**, proved by the kernel for every module that is
   lifted. The lifter (untrusted) claims an effect per function: what it may write, grow
   and which globals it may set. One theorem proved once (`Frame.sound`) turns a checked
   claim into `fN.frame`: for every host, fuel, arguments and store, the result store is
   related to the initial one as the effect says (memory unchanged, or same size, globals
   outside the set unchanged, ...). A function has a contract when its checked effect is
   anything other than "may do anything".
3. **Stack-free summaries** (`python3 -m wasm2lean.props stackfree`): for a loop-free
   function, Lean computes the result as seen outside the function's own stack frame, so
   the frame traffic of unoptimised code disappears from the statement. Separation
   hypotheses between pointer arguments and the frame are discovered, not written.

Frame contracts, target at least 95% of functions:

| Set | Run | Functions | With a contract | | Effects |
|---|---|---|---|---|---|
| dev split | `c2-D-dev` | 1,251 | 1,250 | 99.92% | pure 748, writes 404, writes+globals 75, writes+grows 9, globals 8, grows 6, anything 1 |
| held-out split | `c2-D-heldout` | 235 | 235 | 100% | pure 103, writes 117, writes+globals 12, globals 3 |
| third-party, 27 modules | `c2-D-wild` | 427 | 422 | 98.83% | |
| fuzz, 300 modules | `c2-D-fuzz` | 1,894 | 1,176 | 62.09% | globals 1,083, writes+globals 93, anything 718 |

The fuzz set is below the target for one reason: 708 of its 1,894 functions reach an
imported function, and nothing is assumed about the host, so the only sound effect for
them is "anything" (14 more reach an indirect call into such a function). The corpus
splits have almost no imports. Host contracts (workstream F) are what narrows this.
The count in each run is itself a kernel-checked theorem (`frame.count`) and is only
reported for modules whose every equation was accepted.

Stack-free summaries on the dev split (`c2-D-summaries-dev`, 355 modules, 1,251
functions). "Attempted" means loop-free, not recursive, no indirect call, no call to an
import, and every callee has a summary:

| Build | Functions | Proved | of which with separation hypotheses | Attempted, not proved | Frame bytes removed in |
|---|---|---|---|---|---|
| C `clang -O0` | 182 | 83 | 8 | 0 | 81 functions |
| C `clang -O1` | 171 | 78 | 7 | 0 | 0 |
| C `clang -O2` | 171 | 77 | 7 | 0 | 0 |
| C `clang -Os` (bulk memory) | 172 | 77 | 7 | 0 | 0 |
| C `clang -O0` then `wasm-opt -O3` | 179 | 80 | 4 | 1 | 27 |
| C `zig cc -O2` | 171 | 77 | 7 | 0 | 0 |
| AssemblyScript `-O0`, `-O3` | 73 | 34 | 0 | 6 | 0 |
| hand-written | 73 | 55 | 1 | 1 | 0 |
| Zig, two modes | 59 | 34 | 2 | 0 | 2 |
| **all** | **1,251** | **595** | **43** | **8** | **110** |

Of the 603 attempted summaries 595 are proved (98.7%). The 8 failures are all the same
strict check doing its job: the global that the tool took for the stack pointer is an
ordinary variable there (AssemblyScript counters, a hand-written module), so the result
does depend on it and the command refuses the statement. Not attempted: loop 549,
recursion 64, indirect call 18, a callee without summary 15, call to an import 1, more
than 64 paths 1. Every proved summary depends only on `propext`, `Classical.choice`,
`Quot.sound`.

Held-out split, first touch (`c2-D-summaries-heldout`, logged in
`HELDOUT_TOUCHES.log`; the dev split was at 98.7% of attempted): 235 functions, 85
attempted, **78 proved (91.8% of attempted)**, 21 of them with discovered separation
hypotheses, 7 not proved; not attempted: loop 145, a callee without summary 5. The 7
failures: 3 in a hand-written module whose first global is an ordinary variable (the
same refusal as on dev), and 4 in `ringbuf` (`push` and `pop`, unoptimised and after
`wasm-opt`): they write to `buf[tail]` where `tail` is read from memory, and no
separation hypothesis is generated for an address that depends on a loaded value. That
second kind did not occur on the dev split; it is a real gap and is listed under Not
done. Nothing was changed after this run.

Regression of workstream D (commit `667a66c`; the trusted definitions are those of
workstream C):

| Run | Set | Result |
|---|---|---|
| `c2-D-dev` | dev split | 1133 / 1133 items, 18,128 vectors agree with V8 |
| `c2-D-heldout` | held-out split | 228 / 228 items |
| `c2-D-fuzz` | 300 fuzz modules | 761 / 761 exported functions |
| `c2-D-wild` | 27 third-party modules | 423 / 427 functions (the same 4 `v128` functions) |
| `c2-D-spec`, `c2-D-spec-cps` | official suite, both interpreters | 14,426 pass, 0 fail, 51,103 skipped |
| `c2-D-controls` | 46 negative controls, 4 stress cases | all as expected |

Five of the controls are for the summaries: a frame claimed 8 bytes too small, a frame
claimed in the wrong place, the search for separation hypotheses switched off, and a
function that stores the address of a local through a pointer (not stack-free) all give
no summary; the unmodified module gives all of them.

### B. Floats: every f32/f64 instruction and conversion

Trusted definitions changed in this workstream: `lean/Wasm2Lean/Float.lean` is new
(IEEE 754 binary32/binary64 by exact result and rounding on naturals and integers), and
`Semantics.lean` gives `Instr.fnum` and the saturating truncations their meaning. The
integer semantics is unchanged; the regression below is the "after" run (the "before"
run is workstream D's table above).

Track `floats`: 64 programs written for this track (numeric kernels, conversions with
their boundary values, NaN propagation, min/max and rounding corner cases), split 51/13
by the salted hash before the float semantics existed (`bench/splits/floats.json`).
An item is an exported function of one build; it passes when it is lifted completely,
kernel-certified and bit-exact with V8 on its vectors (floats are compared as bits).

| Set | Modules | Items | Lifted, certified, agree with V8 | Vectors | Frame contract |
|---|---|---|---|---|---|
| dev (`c2-B-floats-dev`) | 207 | 1,049 | **1,049 (100%)** | 16,784 | 1,131 / 1,131 |
| held-out, first touch (`c2-B-floats-heldout`, commit `5da2b43`) | 51 | 266 | **266 (100%)** | 4,256 | 266 / 266 |

Out of distribution, first touch (`c2-B-floats-ood`): 10 binaries published in npm
packages, not written or compiled here, chosen before any of them was lifted by one
criterion (float instructions, no SIMD) and pinned by hash in
`bench/tracks/floats/ood.json`. There are no test vectors for them, so the unit is the
function, lifted completely and kernel-certified.

| Module | Package | Bytes | Functions | Certified | Lean s |
|---|---|---|---|---|---|
| manifold | manifold-3d 4.0.0 | 601,953 | 1,124 | 1,124 | 1,495 |
| clipper2z | clipper2-wasm 0.4.0 | 213,643 | 375 | 375 | 453 |
| box2d | box2d-wasm 7.0.0 | 161,347 | 739 | 739 | 310 |
| kissfft | kissfft-wasm 2.0.1 | 142,846 | 74 | 74 | 57 |
| rnnoise | @echogarden/rnnoise-wasm 0.2.0 | 125,713 | 29 | 29 | 81 |
| squoosh_resize | @jsquash/resize 2.1.1 | 34,545 | 67 | 67 | 83 |
| pffft | @echogarden/pffft-wasm 0.4.2 | 29,291 | 25 | 25 | 63 |
| speex_resampler | @echogarden/speex-resampler-wasm 0.3.0 | 28,088 | 41 | 41 | 54 |
| kissfft (echogarden) | @echogarden/kissfft-wasm 0.2.0 | 20,067 | 31 | 31 | 37 |
| magic_kernel | @jsquash/resize 2.1.1 | 18,760 | 38 | 37 | 30 |
| **Total** | | 1,376,253 | 2,543 | **2,542 (99.96%)** | 2,661 |

499,246 instructions lifted, 34,681 equations checked. The one function that is not
lifted is wasm-bindgen's externref table glue in `magic_kernel` (`table.get`,
`table.set`, `table.grow`, `ref.null`), which has no semantics here; it is not a float
function. Frame contracts on this set: 1,336 of 2,543 functions (52.5%); the others
call imports or go through `call_indirect` on a table the module does not control.
Nothing was changed after this run.

Conformance: the official suite now passes 27,177 commands with 0 failures in both
interpreters (14,426 before floats); the 13 float files account for 12,753 assertions
([per-file table](results/c2-B-spec/SPEC_TABLE.md)).

Regression of workstream B (commit `5da2b43`):

| Run | Set | Result |
|---|---|---|
| `c2-B-dev` | dev split | 1133 / 1133 items, 18,128 vectors agree with V8 |
| `c2-B-heldout` | held-out split | 228 / 228 items |
| `c2-B-fuzz` | 300 fuzz modules | 1348 / 1348 exported functions under the fuzz rule (761 before: exports with float signatures were not run); 1,827 of 1,894 functions lifted completely, 67 partial because of `memory.init` / `data.drop` |
| `c2-B-wild` | 27 third-party modules | 423 / 427 functions (the same 4 `v128` functions) |
| `c2-B-spec`, `c2-B-spec-cps` | official suite, both interpreters | 27,177 pass, 0 fail, 38,352 skipped |
| `c2-B-controls` | negative controls and stress cases | all as expected |

The regression first failed on every module that calls an import: a lifter bug, described
in `CAMPAIGN_LOG.md`. Lean rejected all of them and accepted none wrongly, which is what
invariant 2 asks for. Nine of the controls are for floats (a subtraction stated as an
addition, a comparison with the wrong operator, a trapping truncation stated without its
trap, a saturating conversion with the wrong bound, signed for unsigned, a dropped
demotion, and others); each is rejected in about 2 seconds.

What this does not show: the NaN oracle model is checked against one implementation
(V8 on x86-64) and the suite's `nan:canonical` / `nan:arithmetic` patterns. Float
*proofs* (for example error bounds) are not attempted; the lifted equations state what
the compiled code computes, bit for bit, and nothing more.
