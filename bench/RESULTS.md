# Benchmark results

See [Campaign 2 at a glance](#campaign-2-at-a-glance) for the seven-track totals, first held-out results and trust assumptions.

## Campaign 1

These initial runs used Lean 4.37.1, two cores and 7 GB of memory. Raw data is in `bench/results/<run>/results.json`.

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

The original experiments used Lean 4.37.1 on four cores with 15 GB of memory.
The final Rust property runs and integration tests also use isolated Ubuntu
24.04 runners with the same Lean version. Timings belong to the listed runs.
Each parallel job reports the largest individual process, so it is possible
for aggregate memory use to be higher. The earlier corpus is now a regression
set. The [evaluation log](results/HELDOUT_TOUCHES.log) distinguishes first
evaluations from repeats.

### Campaign 2 at a glance

For a benchmark item to pass, its required code must be lifted, the kernel
must accept its certificates with only the three standard axioms, and the
model must agree with the comparison runtime or runtimes. The last check
uses concrete examples. The resulting count measures coverage across these
cases. The target was at least 10,000 items. The separate equivalence proofs quantify over inputs under the stated
hypotheses.

| Track | Dev | Held-out, first run | Lifted | Certified | Agree | All three |
|---|---:|---:|---:|---:|---:|---:|
| Corpus | [1,133 / 1,133](results/c2-E3-dev/summary.txt) | [228 / 228](results/heldout-first-touch/summary.txt) | 1,361 | 1,361 | 1,361 | 1,361 / 1,361 |
| Floats | [1,049 / 1,049](results/c2-B-floats-dev/summary.txt) | [266 / 266](results/c2-B-floats-heldout/summary.txt) | 1,315 | 1,315 | 1,315 | 1,315 / 1,315 |
| WASI | [292 / 292](results/c2-F2-wasi-dev/summary.txt) | [58 / 62](results/c2-F2-wasi-heldout/summary.txt) | 354 | 354 | 350 | 350 / 354 |
| Linked programs | [253 / 261](results/c2-G3-multi-dev/summary.txt) | [73 / 73](results/c2-G-multi-heldout/summary.txt) | 329 | 326 | 330 | 326 / 334 |
| Rust | [995 / 995](results/c2-H-rust-dev/summary.txt) | [230 / 230](results/c2-H-rust-heldout/summary.txt) | 1,225 | 1,225 | 1,225 | 1,225 / 1,225 |
| Rust WASI | [407 / 408](results/c2-H-rustwasi-dev-01/summary.txt) | [105 / 105](results/c2-H-rustwasi-heldout/summary.txt) | 513 | 513 | 512 | 512 / 513 |
| Generated large | [15,586 / 15,586](results/c2-C2-large-dev/summary.txt) | [3,359 / 3,359](results/c2-C2-large-heldout/summary.txt) | 18,945 | 18,945 | 18,945 | 18,945 / 18,945 |
| Excluding generated large | | | 5,097 | 5,094 | 5,093 | **5,089 / 5,102** |
| All tracks | | | 24,042 | 24,039 | 24,038 | **24,034 / 24,047** |

Run `python3 bench/campaign_totals.py` to regenerate this table. It counts the
intersection of the three outcomes for each item and checks that no program
crosses the split. The links lead to the recorded runs. Entries in the first
two columns count items passing all three checks. The next three columns give
independent totals. An item is an exported function for the corpus, floats,
Rust and large tracks, or a build and test case for linked or WASI programs.
The ten generated large modules supply 18,945 of 24,047 items. Fuzz inputs,
unlabelled third-party modules, the official test suites and repeated runs add
nothing to these totals.

| Goal | Evidence | Section |
|---|---|---|
| Conformance | Both single-module interpreters pass 27,177 commands with zero failures. They skip 38,352 with recorded reasons. The linked interpreters pass 27,590. | A, G |
| Floating point | All scalar f32 and f64 operations and conversions are modeled. The host supplies the NaN choices that Wasm leaves open. | B |
| Certify a megabyte | The 2,478,606-byte resvg binary, the 1,056,860-byte Brotli binary and two generated modules of 1.28 and 1.29 MB pass kernel checking. The generated modules also agree with V8. | C |
| Memory | Frame contracts describe what can change on success, trap and exit. Stack-free summaries hide dead stack space on return. | D |
| Automatic properties | On the development corpus, 1,250 of 1,251 functions have a frame contract. Exact trap conditions and fuel bounds cover all 621 attempted functions among 623 loop-free functions. | D, E |
| Equivalence across builds | On loop-free pairs, 1,018 / 1,060 dev (732 kernel only and 286 using `bv_decide`), 126 / 141 held-out. Whole-state results are 761 and 96. The first held-out result of 89.4% missed the 95% target. | E |
| WASI preview 1 | The model supplies 32 of 46 functions. The official WASI set has 72 / 72 certified and 40 / 72 matching both runtimes on first evaluation. | F |
| Linked programs | The link certificate connects instances to shared state. The multi-module track has 326 / 334 passing items. | G |
| Rust | The plain Rust track proves equivalence for 299 / 536 loop-free dev pairs and 82 / 141 held-out pairs. All 3,205 third-party Rust functions certified. | H |
| Use | The CLI, a six-function tutorial, CI and independent checking cover the path from a binary to a theorem. | I |

#### What is trusted

The basis for a certificate is the Lean kernel, the project's definitions
of decoding and execution, and at most `propext`, `Classical.choice` and
`Quot.sound`. Large-input proofs compose lemmas about byte ranges and code
lookup. The audit covers generated theorems and axioms, including unused
axioms. A rejected declaration cannot be rescued by an admitted theorem.
The Python parser and lifter propose terms for Lean to check. Checking the
statement, byte literal, scope and hypotheses is still essential.

The definitions include primitive types, arithmetic, floating point, memory,
the decoder and continuation-passing execution. The direct interpreter has a
proof of equality to the reference one. Linking adds the definitions in
`Link.lean`. A claim about the concrete WASI model also uses `Wasi.lean`.
Other host theorems quantify over an arbitrary host or an explicit contract.
The [trust discussion](../README.md#what-is-trusted-and-what-is-checked)
links the definitions. No proof connects this whole model to the official
Wasm specification.

Properties relying on `bv_decide` or `native_decide` require native evaluation
and are counted separately from kernel-only results. The equations and
decode certificates have no such exception. A theorem depending on `sorryAx`
does not count. The `equiv-state-sorry-not-counted` control checks this rule
on whole-state comparisons.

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

### C. Scale and large modules

The kernel checks the bytes in ranges, the code in function groups, and
long functions in segments of at most 200 instructions. Groups have a
proved lookup lemma, so reaching a function at the end of a large module
no longer requires reducing the entire list prefix. A large equation batch
can be split across several files with explicit imports. The root audits
the whole generated namespace. The controls include a changed constant
in a split segment and an unused axiom.

**Generated track.** Ten deterministic C programs compiled with Clang
`-O2` range from 61 KB to 1.29 MB. We froze the [source split](splits/large.json)
before lifting. Each item is one export with 16 test vectors. We compare
the return or trap and final memory hash with V8.

The [original dev run](results/c2-C2-large-dev/summary.txt) and
[rerun](results/c2-C3-large-dev/summary.txt) agree on every item across
249,376 vectors. Both used one Lean process at a time. CPU time is summed
over Lean processes and excludes generation and differential tests.
The last column gives the larger of the two peak process sizes.

| module | bytes | instructions | functions | passed / items | equations | Lean files | Lean CPU s, before the fix | after the fix | ms per instruction, after | peak MB |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `064k_b` | 61,283 | 24,444 | 377 | 258 / 258 | 2,589 | 9 | 114 | 138 | 5.64 | 2,649 |
| `064k_a` | 64,595 | 25,635 | 404 | 275 / 275 | 2,750 | 9 | 136 | 137 | 5.34 | 2,691 |
| `128k_a` | 122,842 | 48,626 | 769 | 547 / 547 | 5,420 | 13 | 240 | 260 | 5.34 | 2,744 |
| `128k_b` | 138,136 | 56,166 | 804 | 536 / 536 | 5,679 | 15 | 264 | 284 | 5.06 | 2,669 |
| `256k_a` | 263,932 | 107,007 | 1,590 | 1,096 / 1,096 | 10,809 | 23 | 539 | 497 | 4.64 | 2,686 |
| `512k_a` | 490,672 | 194,605 | 3,075 | 2,137 / 2,137 | 21,062 | 41 | 1,257 | 1,063 | 5.46 | 2,878 |
| `1m_a` | 1,276,455 | 514,004 | 7,742 | 5,407 / 5,407 | 54,036 | 99 | 4,807 | 2,873 | 5.59 | 5,052 |
| `1m_b` | 1,286,934 | 519,087 | 7,734 | 5,330 / 5,330 | 54,048 | 101 | 4,771 | 1,849 | 3.56 | 5,105 |
| all | 3,704,849 | 1,489,574 | 22,495 | **15,586 / 15,586** | 156,393 | | 12,129 | 7,101 | | |

**Held-out, first evaluation.** These are the results before the lookup
optimization. The [two held-out modules](results/c2-C2-large-heldout/summary.txt)
contribute 3,359 / 3,359 passing exports. Their timings are separate from
the dev scaling comparison.

| module | bytes | instructions | functions | passed / items | equations | Lean files | Lean CPU s | ms per instruction | peak MB |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `256k_b` | 268,641 | 109,146 | 1,579 | **1,128 / 1,128** | 11,265 | 25 | 635 | 5.82 | 2,833 |
| `512k_b` | 530,514 | 213,998 | 3,159 | **2,231 / 2,231** | 22,325 | 43 | 1,516 | 7.09 | 2,894 |

**Third-party binaries.** The [pinned npm modules](tracks/large/ood.json)
were fetched outside the checkout and checked against their SHA-256
digests. The [results](results/c2-C2-large-ood/wild.json) measure lifting
and kernel certification only. We lack comparable runtime inputs for these
binaries. The [jobs](https://github.com/ANRGUSC/wasm2lean/actions/runs/50578011991)
ran one module per runner, with one Lean process at a time.

| module | package | bytes | functions | instructions | certified | equations | Lean files | Lean CPU s | peak MB |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `tree_sitter` | web-tree-sitter 0.27.3 | 212,756 | 282 | 90,238 | **282** | 6,577 | 46 | 430 | 3,059 |
| `harfbuzz` | harfbuzzjs 1.6.4 | 444,394 | 1,039 | 162,597 | **1,039** | 12,575 | 39 | 822 | 3,096 |
| `quickjs` | @jitl/quickjs-wasmfile-release-sync 0.32.0 | 503,134 | 1,321 | 180,782 | **1,321** | 16,246 | 46 | 830 | 3,076 |
| `rollup` | @rollup/wasm-node 5.0.2 | 589,500 | 2,010 | 224,713 | 1,999 | 17,105 | 55 | 1,483 | 3,300 |
| `harfbuzz_subset` | harfbuzzjs 1.6.4 | 683,531 | 1,807 | 298,114 | **1,807** | 22,283 | 72 | 2,018 | 5,577 |
| `sql_js` | sql.js 1.17.0 | 688,280 | 1,970 | 278,648 | **1,970** | 25,154 | 78 | 1,767 | 3,172 |
| `sqlite3` | @sqlite.org/sqlite-wasm 3.55.0-build1 | 909,466 | 2,742 | 354,332 | **2,742** | 31,241 | 94 | 2,782 | 3,480 |
| `brotli_wasm` | brotli-wasm 3.0.1 | 1,056,860 | 944 | 172,570 | **944** | 12,204 | 41 | 808 | 3,178 |
| `resvg` | @resvg/resvg-wasm 2.6.2 | 2,478,606 | 1,433 | 935,965 | **1,433** | 50,019 | 268 | 4,247 | 6,484 |
| all | | | 13,548 | 2,697,959 | 13,537 | | | | |

Seven binaries were new at evaluation time. They account for **12,311 /
12,322** certified functions. The other two are repeats. Brotli had passed
during the original C work. Tree-sitter's lexer triggered the change to
split equation files. The initial attempt exhausted memory and produced
no completed module. The rerun certified all 282 functions, with a peak
of 3,059 MB. The [touch log](results/HELDOUT_TOUCHES.log) preserves this
distinction.

All eleven missing functions belong to Rollup. Six use `externref` signatures.
Five have partial semantics. The binary uses `table.get`, `table.set`,
`table.grow` and `ref.null`. Its decode certificate and axiom audit passed.
The largest module, `resvg`, has 2,478,606 bytes and 935,965 lifted
instructions. All 1,433 functions were certified in 268 Lean files.
The largest process used 6,484 MB.

#### How the cost grows

![CPU time per thousand instructions and peak memory by module size](results/c2-C3-large-dev/scaling.svg)

For the original host, Lean CPU cost before the fix rose from 4.65 ms per
instruction on `064k_b` to 9.35 ms on `1m_a`. After the fix the same two
modules cost 5.64 and 5.59 ms per instruction, over a 21-fold span in
instruction count. On `1m_a`, Lean wall time fell from 4,798 to 2,865 s
(40.3% less). On smaller modules the effect varies. This is an empirical
comparison on generated inputs.

The final `1m_b` run used a separate GitHub runner. Its 1,849 CPU seconds
are plotted separately because the hardware changed. Seven unchanged
checkpoints were carried into the rerun. The 2,406 s wall time in its
summary covers only that final invocation. The cost of the third-party
modules varies with their code. The open circle marks Rollup, where the
instruction count describes the code lifted.

Rebuild the plot from the committed reports with the following command.

```sh
python3 bench/scaling.py 'c2-C2-large-dev=Before lookup fix' 'c2-C3-large-dev=After lookup fix' \
  --point 'c2-C3-large-dev/large_1m_b=After fix, separate runner' \
  --ood 'c2-C2-large-ood=Third party' --out bench/results/c2-C3-large-dev
```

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

### E. Push-button properties: frame contract, trap-freedom, termination bound, equivalence of builds

    wasm2lean prove no-trap|terminates|frame|all FUNC module.wasm
    wasm2lean equiv a.wasm b.wasm [--func NAME]

Both commands lift the module, have the kernel certify it, and then ask Lean for the
property. The Python side writes only the left-hand sides; what a theorem says is
computed by Lean (`w2l_summary`), and a property counts only when Lean added the theorem,
printed its axioms, and they are the three standard ones, or those plus `bv_decide`'s
native-evaluation axioms. A theorem that needed `bv_decide` is counted apart and never as
kernel-only; one admitted after an error carries `sorryAx` and counts as not proved.
Nothing in this workstream is trusted: the tactics, the simp sets and the lemmas are in
`Props.lean` and `Summary.lean`, proved there. To read the statements one reads, besides
the trusted semantics, `FRes.isTrap`, `FRes.isOof`, `FRes.obs` and `FRes.state` (with
`FState`, `Value.pick`, `Mem.outside`), and `Mem.hasData` for an equivalence under a
data-segment hypothesis.

What is stated, for a function without loops whose callees have none (one finite tree):

| theorem | statement |
|---|---|
| `fN.frame` | the frame contract of workstream D (checked with the module) |
| `fN.trapsx` | `FRes.isTrap (fN host (fuel + D) mem w g… a…) = t`: the exact trap condition, `false` when it never traps |
| `fN.oofx` | `FRes.isOof (fN host (fuel + D) …) = t`; `t = false` is the termination bound: `D` steps of fuel are enough, for every input |
| `eqvK` | `FRes.obs (A.f host (fuel + D) …) = FRes.obs (B.g host (fuel' + D') …)`: the same results, trap or exit code and host trace, for the same arguments, memory, host state, stack pointer and values of the globals that correspond |
| `eqsK` | the same with `FRes.state`: also the same memory outside the stack frames and the same values of the corresponding globals after a return, a trap or an exit |

When a test is not `false`, the theorem still holds and the test is the residual goal (the
exact condition under which the function traps); when an equivalence is not proved, the
command prints the case that stayed open. For a function with a loop, the trap test of one
iteration is taken as the candidate invariant and proved by induction on the fuel
(`fN.never_traps.holds`, or `fN.loop_nt` under a computed condition).

#### Dev split (`c2-E3-props-dev`, commit `577708e`)

Push-button properties on the 355 modules (1,251 functions):

| property | result | kernel only | with `bv_decide` |
|---|---|---:|---:|
| frame contract (`fN.frame`) | 1,250 of 1,251 functions (99.9%) | all | 0 |
| loop-free functions attempted | 621 of 623 (not attempted: more than 64 paths 1, call to an import 1) | | |
| summary (`fN.sx`) | 621 of 621 | | |
| exact trap condition (`fN.trapsx`) | decided for 621 of 621: never traps 504, traps exactly when the stated test holds 117 | 496 of the 504 | 8 of the 504 |
| termination bound (`fN.oofx = false`) | 621 of 621 | 621 | 0 |
| trap-freedom of loops (not nested, no memory) | 104 in scope: 89 proved for all inputs, 3 under a computed condition, 12 not proved | 92 | 0 |

Equivalence of builds: every function that two builds of one program export, compared across every pair of the program's builds (2,430 pairs of functions in 755 pairs of modules):

| | pairs | proved equivalent (`FRes.obs`) | kernel only | with `bv_decide` | under a data-segment hypothesis | also on the whole state (`FRes.state`) |
|---|---:|---:|---:|---:|---:|---:|
| **loop-free in both builds** | 1,060 | **1,018 (96.0%)** | 732 | 286 | 24 (without: 994, 93.8%) | 761 (71.8%) |
| with a loop in a build | 1,370 | 0 (not attempted: loop 1,220, recursion 111, calls a function without summary 39) | | | | |

Loop-free pairs not proved: 41 attempted (an open case 27, Lean did not finish 14) and 1 not attempted (more than 64 paths 1). Of the 1,018, 2 read a global other than the stack pointer that the statement ties to the corresponding global of the other build, and 314 tie the stack pointers where only one build has a frame.

Per pair of builds (loop-free pairs; `wopt-O3` is binaryen's `wasm-opt -O3` applied to the `clang-O0` build, so the row `clang-O0 / wopt-O3` is the optimiser's before and after):

| builds compared | loop-free pairs | proved | not proved | also on the whole state |
|---|---:|---:|---:|---:|
| `asc-O0` / `asc-O3` | 17 | 13 | 4 | 13 |
| `clang-O0` / `clang-O1` | 68 | 66 | 2 | 65 |
| `clang-O0` / `clang-O2` | 68 | 66 | 2 | 65 |
| `clang-O0` / `clang-Os-bulk` | 68 | 66 | 2 | 65 |
| **`clang-O0` / `wopt-O3`** (before / after `wasm-opt`) | 68 | **65** | 3 | 16 |
| `clang-O0` / `zigcc-O2` | 68 | 64 | 4 | 61 |
| `clang-O1` / `clang-O2` | 69 | 69 | 0 | 69 |
| `clang-O1` / `clang-Os-bulk` | 69 | 69 | 0 | 69 |
| `clang-O1` / `wopt-O3` | 68 | 66 | 2 | 17 |
| `clang-O1` / `zigcc-O2` | 69 | 65 | 4 | 63 |
| `clang-O2` / `clang-Os-bulk` | 69 | 69 | 0 | 69 |
| `clang-O2` / `wopt-O3` | 68 | 66 | 2 | 17 |
| `clang-O2` / `zigcc-O2` | 69 | 65 | 4 | 63 |
| `clang-Os-bulk` / `wopt-O3` | 68 | 66 | 2 | 17 |
| `clang-Os-bulk` / `zigcc-O2` | 69 | 65 | 4 | 63 |
| `wopt-O3` / `zigcc-O2` | 68 | 62 | 6 | 13 |
| `zig-ReleaseFast` / `zig-ReleaseSmall` | 17 | 16 | 1 | 16 |

The causes of the 42 dev pairs not proved, pair by pair, are in `CAMPAIGN_LOG.md`
("Workstream E", "The numbers"). On the whole state the `wopt-O3` rows are low for a reason
that is in the code, not in the tools: `wasm-opt` turned the stack pointer of the
unoptimised build into a constant, and that build writes its frame at fixed addresses
(17,400 and so on), memory the other builds do not touch. These pairs are equivalent on what
a caller observes and not on the memory.

#### Held-out split, first touch (`c2-E3-props-heldout`, commit `577708e`)

Push-button properties on the 85 modules (235 functions):

| property | result | kernel only | with `bv_decide` |
|---|---|---:|---:|
| frame contract (`fN.frame`) | 235 of 235 functions (100.0%) | all | 0 |
| loop-free functions attempted | 85 of 85 | | |
| summary (`fN.sx`) | 85 of 85 | | |
| exact trap condition (`fN.trapsx`) | decided for 85 of 85: never traps 52, traps exactly when the stated test holds 33 | 52 of the 52 | 0 of the 52 |
| termination bound (`fN.oofx = false`) | 85 of 85 | 85 | 0 |
| trap-freedom of loops (not nested, no memory) | 15 in scope: 13 proved for all inputs, 0 under a computed condition, 2 not proved | 13 | 0 |

Equivalence of builds: every function that two builds of one program export, compared across every pair of the program's builds (491 pairs of functions in 184 pairs of modules):

| | pairs | proved equivalent (`FRes.obs`) | kernel only | with `bv_decide` | under a data-segment hypothesis | also on the whole state (`FRes.state`) |
|---|---:|---:|---:|---:|---:|---:|
| **loop-free in both builds** | 141 | **126 (89.4%)** | 114 | 12 | 0 (without: 126, 89.4%) | 96 (68.1%) |
| with a loop in a build | 350 | 0 (not attempted: loop 333, calls a function without summary 17) | | | | |

Loop-free pairs not proved: 15 attempted (an open case 15, Lean did not finish 0) and 0 not attempted. Of the 126, 0 read a global other than the stack pointer that the statement ties to the corresponding global of the other build, and 36 tie the stack pointers where only one build has a frame.

Per pair of builds (loop-free pairs; `wopt-O3` is binaryen's `wasm-opt -O3` applied to the `clang-O0` build, so the row `clang-O0 / wopt-O3` is the optimiser's before and after):

| builds compared | loop-free pairs | proved | not proved | also on the whole state |
|---|---:|---:|---:|---:|
| `asc-O0` / `asc-O3` | 4 | 4 | 0 | 4 |
| `clang-O0` / `clang-O1` | 9 | 9 | 0 | 9 |
| `clang-O0` / `clang-O2` | 9 | 9 | 0 | 9 |
| `clang-O0` / `clang-Os-bulk` | 9 | 9 | 0 | 9 |
| **`clang-O0` / `wopt-O3`** (before / after `wasm-opt`) | 9 | **6** | 3 | 0 |
| `clang-O0` / `zigcc-O2` | 9 | 9 | 0 | 9 |
| `clang-O1` / `clang-O2` | 9 | 9 | 0 | 9 |
| `clang-O1` / `clang-Os-bulk` | 9 | 9 | 0 | 9 |
| `clang-O1` / `wopt-O3` | 9 | 6 | 3 | 0 |
| `clang-O1` / `zigcc-O2` | 9 | 9 | 0 | 9 |
| `clang-O2` / `clang-Os-bulk` | 9 | 9 | 0 | 9 |
| `clang-O2` / `wopt-O3` | 9 | 6 | 3 | 0 |
| `clang-O2` / `zigcc-O2` | 9 | 9 | 0 | 9 |
| `clang-Os-bulk` / `wopt-O3` | 9 | 6 | 3 | 0 |
| `clang-Os-bulk` / `zigcc-O2` | 9 | 9 | 0 | 9 |
| `wopt-O3` / `zigcc-O2` | 9 | 6 | 3 | 0 |
| `zig-ReleaseFast` / `zig-ReleaseSmall` | 2 | 2 | 0 | 2 |

The held-out split is **below the 95% target: 126 of 141 (89.4%)**, against 96.0% on dev.
All 15 open pairs are the `wopt-O3` build against another build, in three functions that
write or read through a pointer argument (`outparams` divmod and swap_if, `trap_paths`
checked_index). The `wopt-O3` build keeps its frame at fixed addresses (17,392 to 17,404),
and the open case Lean prints shows it reading a value back from that frame after a store
through the pointer argument. With the pointer at that slot the two builds return different
values, so these statements do not hold as written: what is missing is a separation
hypothesis between pointer arguments and a fixed frame, which the tool generates for frames
below the stack pointer but not for this one.
Nothing was changed after this run; the touch is logged.

#### What changed the numbers

| run | commit | loop-free build pairs proved equivalent |
|---|---|---|
| `c2-E-dev-01`, first full run | `e07f9c5` | 913 of 1,060 (86.1%) |
| `c2-E-props-dev`, handed-over code | `c92b04c` | 995 of 1,060 (93.9%); 971 without a data-segment hypothesis |
| `c2-E2-props-dev` | `28477bc` | 1,018 of 1,060 (96.0%); 994 without a data-segment hypothesis; 761 also on the whole state |
| `c2-E3-props-dev`, the final commit | `577708e` | 1,018 of 1,060 (96.0%); 994 without a data-segment hypothesis; 761 also on the whole state |

From the first to the second: `br_table` tests as bit-vector comparisons, `x - x/y*y`
normalised to `x % y`, reordered operations, separation on a constant address, data-segment
hypotheses. From the second to the third: calls through a static table, address tests that
differ in the order of an addition, and the corresponding globals tied in the statement.
The last is a change of definition (more hypotheses, so a weaker statement); the pairs whose
proof reads such a global are counted on their own line above.

#### Regression of workstream E (`c2-E3`, commit `c3d109e`; the property runs recorded `577708e`, which adds only the campaign log)

| step | result | wall s | CPU s | largest process MB |
|---|---|---:|---:|---:|
| `controls` | all negative controls rejected, all stress cases accepted | 333 | 376 | 1928 |
| `inplace` | as expected: stores on 257 pages are written in place | 3 | 3 | 180 |
| `trap-store` | 27 cases, 163 steps: six runners agree | 7 | 8 | 44 |
| `spec` | 27,177 pass, 0 fail, 38,352 skipped | 13 | 25 | 522 |
| `spec-cps` | 27,177 pass, 0 fail, 38,352 skipped (CPS) | 13 | 26 | 512 |
| `dev` | 1,133 / 1,133 items | 345 | 828 | 2050 |
| `heldout` | 228 / 228 items | 77 | 184 | 1882 |
| `summaries-dev` | 595 proved of 603 attempted | 1418 | 2106 | 3410 |
| `summaries-heldout` | 78 proved of 85 attempted | 244 | 465 | 1927 |
| `props-dev` | frame contract 1250 / 1251; loop-free build pairs 1018 / 1060 (96.0%) | 7106 | 12451 | 7111 |
| `props-heldout` | frame contract 235 / 235; loop-free build pairs 126 / 141 (89.4%) | 286 | 542 | 1751 |

11 steps, none failed, 2.7 h wall, 4.7 h CPU on 4 cores; the largest single process used 7111 MB.

### F. Host and WASI: a host interface, a WASI preview 1 model, traps that keep the store

Trusted definitions changed in this workstream, in two steps, each with the regression
before and after (details in `CAMPAIGN_LOG.md`, "Workstream F"):

1. **The host interface** ("semantics v2"): an import is a function of the host that
   reads and writes the caller's memory and globals and may return, trap or exit;
   `proc_exit` is an outcome of its own (`Res.exit`, `FRes.exit`).
   `lean/Wasm2Lean/Wasi.lean` is new: a model of 32 functions of WASI preview 1. It is
   trusted only for theorems that name the model.
2. **Traps and exits carry the whole store** ("semantics v3", issue #6): main's
   correction `cd6f7ef` merged in and extended to host calls and exits. A callee that
   stores 7 at address 0, sets a global to 9 and traps leaves 7 and 9 for the next
   invocation on the same instance.

Track `wasi`: 60 programs (C with wasi-sdk 29 and `zig cc`, Rust `wasm32-wasip1` in two
profiles, Zig in two modes, hand-written WAT) written before the model existed and
split 80/20 by the salted hash before development. An item is a (module, case) pair: a
build of a program with arguments, environment, standard input and files. It passes
when the module is lifted completely, kernel-certified with a clean audit, and the
model, Node's `node:wasi` and wasmtime 45 agree on exit status or trap, standard output,
standard error and the files left behind.

| Set | Modules | Items | Lifted | Certified | Agree with Node and wasmtime | All three | Functions | Instructions |
|---|---|---|---|---|---|---|---|---|
| dev, first rerun after the correction (`c2-F-wasi-dev`, `001737b`) | 88 | 292 | 292 | 292 | 290 | 99.32% | 9,251 | 1,234,780 |
| dev (`c2-F2-wasi-dev`, `d0d3302`) | 88 | 292 | 292 | 292 | 292 | **100%** | 9,251 | 1,234,780 |
| **held-out, first touch** (`c2-F2-wasi-heldout`, `bf55f1e`) | 20 | 62 | 62 | 62 | 58 | **93.55%** | 1,960 | 245,011 |
| out of distribution, first touch: the official `wasi-testsuite` (`c2-F2-wasi-ood`, `80bef6b`) | 72 | 72 | 72 | 72 | 40 | **55.56%** | 17,200 | 1,439,428 |

Every module of the track is lifted completely and certified; a failing item is a run on
which the model and the two runtimes differ.

- **Dev.** The first rerun after the correction had 290 of 292: two `zig cc` builds were
  right and too slow (the store copy described below). After the repair 292 of 292;
  107,037 equations checked, 3,982 host calls on the model, none with a pointer out of
  bounds; Lean 7,021 s.
- **Held-out, first touch: 58 of 62.** The four failures are one program, `c_stat`, in
  its two builds and two cases, and one line of its output: it prints `st_size` of the
  directory `.`. Node and wasmtime pass the host file system's number through (4096 on
  this machine's ext4); the model's directories have size 0. The number is a property of
  the machine the reference runtimes ran on, not of WASI, so the model was not changed
  to print 4096 and there is no later number. A program that prints it is not
  reproducible across hosts; a fairer track would not contain it, and it stays in as
  written.
- **Out of distribution, first touch: 40 of 72.** The official test suite of the WASI
  subgroup (`WebAssembly/wasi-testsuite`, pinned commit `de056c6`, the 72 preview 1
  programs in AssemblyScript, C and Rust; nobody here wrote or compiled them). All 72
  modules are lifted completely and certified (17,200 functions, 136,814 equations,
  1,439,428 instructions, Lean 9,151 s). On behaviour the model agrees with both runtimes
  on 40. The suite is hard on the runtimes too: Node and wasmtime agree with each other
  on 59 of the 72, and the expectation each test states for itself is met by wasmtime on
  71, by Node on 59 and by the model on 41. The 32 that do not agree:
  20 import a function the model does not have (`path_symlink` 8, `fd_allocate` 3,
  `fd_renumber` 3, `fd_fdstat_set_rights`, `fd_filestat_set_times`, `path_link`,
  `path_readlink`, `poll_oneoff`, `sock_shutdown` 2), and the run stops as `unsupported`,
  never with a guessed answer;
  6 fail an assertion on the model that both runtimes pass (directory descriptors:
  `fdopendir`, seeking in a directory, `st_dev`/`st_ino`, opening the preopened directory
  itself, trailing slashes);
  4 fail on the model and on Node alike and pass on wasmtime (timestamps and rights);
  1 agrees with Node and not with wasmtime (`fd_readdir` cookies);
  1 leaves a different file behind (`pwrite` on a descriptor opened with `O_APPEND`).
  Nothing was changed after this run. These are gaps of the model, listed under
  "Not done in F" in `CAMPAIGN_LOG.md`; none of them is a certified wrong statement, because certification is about
  the module and is complete on all 72.
- By language on the suite: AssemblyScript 12 of 12, C 9 of 14, Rust 19 of 46.

Frame contracts on the dev split: with nothing assumed about the imports, 3,071 of 9,251
functions (33.2%) have an effect other than "anything", because most functions of a
program with a C library reach an import. For every host that satisfies the WASI
interface contract (`Wasi.Contract`; the model is proved to satisfy it): 9,251 of 9,251.
The second number is conditional on that contract and is reported as such.

On the three programs where Node and wasmtime disagree with each other (a pointer out of
bounds, a bad clock id, a grow past the limit), the lenient model agrees with Node and
the strict model with wasmtime (`c2-F2-wasi-divergent`).

#### The trap-state correction (issue #6)

`bench/trap_store.py` (step `trap-store`): 16 scripts, 77 steps on live instances; every
trap or exit is followed by a reader on the same instance, and every case states the
values that must be read. Both interpreters, Node and wasmtime (through its Python
embedding, which keeps an instance alive across a trap) agree on every step. Beyond
main's cases it covers imported functions that return between the writes and the trap,
an imported function that traps itself, WASI programs that write output and are written
to by the host before a trap or a `proc_exit` (also in a callee), three nested callees
with overlapping writes, trap after trap, readers that trap again, and a start function
that traps. Seven negative controls (`trap-*`) state a wrong store at a trap (memory
rolled back, a global rolled back, the callee's store dropped, the caller running on,
the store dropped at a host trap or exit); the kernel rejects each.

Which guarantees hold only for successful returns: the stack-free summaries state memory
and globals for a return and only the host state for a trap or an exit; the lifted
equations and the frame contracts hold for all three outcomes (table in
`CAMPAIGN_LOG.md`).

The rerun the issue asks for found a cost of the correction that no value shows. Since
a trap result refers to the store, compiled code copied the whole memory at every store
instruction; on `main` as well. The first rerun (`c2-F-*`, commit `001737b`) had WASI dev
at 290 of 292: two `zig cc` builds with a memory of 257 pages gave the right output and
needed more than the 120 s the track allows. The repair is in `Direct.lean`, outside the
trusted definitions, with the equality proofs kept (`storeD_eq` and others, `invoke_eq`
unchanged in statement); 200,000 stores on 257 pages take 0.3 s instead of 290 s. Step
`inplace` keeps it so. The compiled reference definition (`--cps`) still copies and is
used for short cross-checks only; see "Not done in F" in `CAMPAIGN_LOG.md`.

#### Regression of workstream F after the correction (`c2-F2`, commit `d0d3302`)

All numbers are from the direct-style interpreter (proved equal to the semantics by
`invoke_eq`) unless the row says CPS. "Largest process" is the largest resident set of
any single process the step started.

| Step | Result | Wall s | CPU s | Largest process MB |
|---|---|---:|---:|---:|
| `inplace` | as expected: 200,000 stores, calls, fills on 257 pages within time and memory limits | 3 | 3 | 180 |
| `trap-store` | 16 cases, 77 steps: direct, CPS, Node, wasmtime agree; every stated value read | 4 | 4 | 44 |
| `spec` | 27,177 pass, 0 fail, 38,352 skipped | 11 | 25 | 522 |
| `spec-cps` | 27,177 pass, 0 fail, 38,352 skipped (CPS) | 12 | 27 | 520 |
| `controls` | all negative controls rejected, all stress cases accepted | 181 | 204 | 1920 |
| `dev` | 1,133 / 1,133 items | 255 | 679 | 2027 |
| `heldout` | 228 / 228 items | 61 | 163 | 1860 |
| `fuzz` | 1,348 / 1,348 exported functions | 487 | 1299 | 2414 |
| `wild` | 423 / 427 functions (the same 4 `v128` functions) | 328 | 429 | 3758 |
| `floats-dev` | 1,049 / 1,049 items | 197 | 439 | 2331 |
| `floats-heldout` | 266 / 266 items | 42 | 97 | 1834 |
| `floats-ood` | 2,542 / 2,543 functions of 10 third-party modules, as in workstream B | 1257 | 2486 | 3660 |
| `summaries-dev` | 595 proved of 603 attempted, as in workstream D (after the step limit, see below) | 897 | 1741 | 3369 |
| `summaries-heldout` | 78 proved of 85 attempted, as in workstream D | 209 | 405 | 1906 |
| `wasi-divergent` | 3 programs, each agrees with the runtime of its kind | 0 | 0 | 43 |
| `wasi-dev` | 292 / 292 items | 3265 | 6187 | 4044 |
| `wasi-heldout` | 58 / 62 items (first touch) | 600 | 1178 | 3716 |
| `wasi-ood` | 72 / 72 modules certified; 40 / 72 agree with both runtimes (first touch) | 3710 | 7200 | 3300 |

18 steps, 3.2 h wall, 6.3 h CPU on 4 cores; the largest single process used 4044 MB.

Commits: the steps ran at `d0d3302` except `wasi-heldout` (`bf55f1e`), `floats-ood`
(`1ec2143`), and `summaries-dev`, `summaries-heldout`, `controls`, `wasi-ood` (`80bef6b`).
Between `d0d3302` and `80bef6b` two source files changed: the benchmark harness records a
symbolic link that a program leaves behind by its target (a test of the WASI suite leaves
a dangling one, which stopped the run), and the summary tactics got a step limit of
4,000,000. The second is a consequence of the correction: since a trap carries the store,
every trapping alternative of a summary contains the memory at that point, and one
summary of the dev split (`c/utf8`, `wopt-O3`) ran into `simp`'s default limit of 100,000
steps. The runs at `d0d3302` had 594 proved and 9 not proved; with the limit raised it
is 595 and 8 again, as before the correction. Certificates do not use these tactics.
The run was interrupted three times by restarts of the machine and resumed
(`--resume` skips modules that are finished); times are sums over the pieces.

The official suite: 27,177 commands pass and 0 fail in each interpreter, the same 27,177
as before the correction. Skipped, reported separately: 38,352 (the reasons are those of
section A after floats: SIMD, `dep`, no validator, memory64, text format, multi-memory,
GC and the other proposals outside the claimed feature set).

Axioms: every certificate, frame contract and summary counted above depends only on
`propext`, `Classical.choice`, `Quot.sound` (`#w2l_audit` per module; a module with
anything else is not counted as certified). The proof that the two interpreters agree
(`invoke_eq`, with the new `*D_eq` lemmas) uses the same three. Nothing in this
workstream uses `native_decide` or `bv_decide`.

### G. Several modules: linking semantics, link certificates, traps across instances

New in this workstream: `lean/Wasm2Lean/Link.lean` (programs of several modules:
instantiation in order, imports bound by name to exports of earlier instances or to the
outside, shared memories, tables and globals, start functions). It is trusted for
theorems about linked programs and for nothing else; `Semantics.lean` is that of
workstream F. A module is lifted once, and its equations hold in every program it is
linked into, because everything outside an instance is its host and the equations are
stated for every host. `wasm2lean link NAME=a.wasm NAME=b.wasm` writes the link
certificate: the layout the semantics computes, and one equation per function import
bound inside the program (details in `CAMPAIGN_LOG.md`, "Workstream G").

Track `multi`: 43 programs of 2 to 4 modules (hand-written WAT, C modules sharing one
memory and one function table, Rust `no_std` crates, WASI commands of several modules),
split 34/9 by the salted hash before development. An item is one case of one build of a
program. It passes when every module is lifted completely, the modules and the link
certificate are accepted by the kernel, and the model agrees with both Node and
wasmtime.

| Set | Builds | Programs | Modules | Items | Lifted | Certified | Agree with Node and wasmtime | All three |
|---|---|---|---|---|---|---|---|---|
| dev (`c2-G3-multi-dev`) | 45 | 34 | 118 | 261 | 256 | 253 | 257 | **96.93%** |
| held-out, first touch (`c2-G-multi-heldout`) and again (`c2-G3-multi-heldout`) | 13 | 9 | 34 | 73 | 73 | 73 | 73 | **100%** |

- Dev is below the target of 100% and is reported as it is. The 8 failing items are two
  programs: `bulk_shared` (4 items not lifted, not agreeing: it uses `memory.init` and
  `data.drop`, which have no semantics) and `global_chain` (4 items that agree with both
  runtimes and are not counted as certified: one instance imports the same global under
  two names, and its lifted equations are not connected to the program).
- Programs whose every run agrees with both runtimes: 33 of 34 on dev and 9 of 9 on
  held-out, 42 in all (the campaign's target was at least 30).
- Link certificates: 58 of 58 builds accepted by the kernel (330 link theorems); 136 of
  the 190 function imports are bound to another instance, with one link equation each.
- Twelve negative controls for the link certificate (an import bound to the wrong
  function or instance, an outside import claimed inside and the reverse, a shared memory
  claimed own, a global at the wrong address, a shared table claimed private and the
  reverse, changed limits, two programs that must not link): each rejected.

The official suite on the linking semantics: 27,590 commands pass and 0 fail in both
interpreters (37,939 skipped). That is the 27,177 of the single-module runner plus 413
that need `register`; the 34 files that link instances account for 761 passes. The first
touch (`c2-G-speclink-first`) was 27,543 passes and 6 failures, all in the linking
files; two fixes followed (the current size of a memory at link time, taint along
imports from an instance that did not instantiate).

Generated programs (`bench/fuzz_link.py`): every random module of the fuzzer is put
between a support module and a main module, so each call crosses two instance
boundaries. 3,942 items from 292 programs (876 modules): the model agrees
with both runtimes on 3,940. On the other two Node and wasmtime differ from each other in
the bits of a NaN, and the model gives Node's. 2,852 items (72.35%) also have every
module lifted and certified and count as passing; in the rest the random module uses
`memory.init` or `data.drop`. All 292 link certificates are accepted (3,898 link
theorems).

#### Traps across instances (issue #6)

The first version of `Link.lean` restored the caller from a copy made before the call
and dropped the callee's store on a trap. Now the callee's store is written to the
program state whether it returned, trapped or exited, and the caller reads its memory
and globals back from the program state, never from the earlier copy; `outside` and both
top-level paths do the same. A trapping start function leaves what it wrote into an
imported memory or global with the surviving owner.

`bench/trap_store.py`: 27 cases, 163 steps on live instances, run by six runners (both
interpreters on one instance, both through the linking semantics, V8 and wasmtime
through embeddings that keep instances alive). After every trap a reader is invoked.
Covered: the 7-and-9 case of the issue, shared memory, imported mutable globals,
A → B → C with writes at every level, indirect calls across instances, re-entrancy,
overlapping writes that make a stale restore visible, a trapping start function
inspected through the owner, WASI programs of several modules that exit or trap after
writing. All six agree on every step and every stated value is read.

That these tests would notice the regression is measured (`bench/trap_mutants.py`): 13
mutants of `Link.lean` and of the runners, each losing or rolling back state at a trap
or an exit in one way, are built and run against the same cases. All 13 are killed.

#### Regression of workstream G (`c2-G3`, commit `6a3201b`: G with the final F merged in)

| Step | Result | Wall s | CPU s | Largest process MB |
|---|---|---:|---:|---:|
| `inplace` | as expected: stores on 257 pages are written in place | 3 | 3 | 180 |
| `trap-store` | 27 cases, 163 steps: six runners agree; every stated value read | 10 | 7 | 44 |
| `trap-mutants` | 13 of 13 mutants killed; the unmodified copy passes | 99 | 108 | 543 |
| `spec` | 27,177 pass, 0 fail, 38,352 skipped | 16 | 24 | 502 |
| `spec-cps` | 27,177 pass, 0 fail, 38,352 skipped (CPS) | 15 | 25 | 512 |
| `spec-link` | 27,590 pass, 0 fail, 37,939 skipped (linking semantics) | 15 | 26 | 675 |
| `spec-link-cps` | 27,590 pass, 0 fail, 37,939 skipped (linking semantics, CPS) | 16 | 27 | 718 |
| `controls` | all negative controls rejected, all stress cases accepted | 232 | 261 | 1918 |
| `multi-dev` | 253 / 261 items | 316 | 622 | 4134 |
| `multi-heldout` | 73 / 73 items | 90 | 178 | 3832 |
| `fuzz-link` | 2,852 / 3,942 items; 3,940 agree with both runtimes | 1091 | 2463 | 2496 |
| `dev` | 1,133 / 1,133 items | 376 | 726 | 2044 |
| `heldout` | 228 / 228 items | 86 | 169 | 1882 |
| `fuzz` | 1,348 / 1,348 exported functions | 630 | 1318 | 2411 |
| `wild` | 423 / 427 functions (the same 4 `v128` functions) | 353 | 458 | 3755 |
| `floats-dev` | 1,049 / 1,049 items | 218 | 438 | 2331 |
| `floats-heldout` | 266 / 266 items | 50 | 100 | 1831 |
| `summaries-dev` | 595 proved of 603 attempted | 884 | 1712 | 3374 |
| `summaries-heldout` | 78 proved of 85 attempted | 199 | 388 | 1914 |

19 steps, none failed, 1.3 h wall, 2.5 h CPU on 4 cores; the largest single process used 4134 MB.
The WASI track and the out-of-distribution sets of F were not rerun on this commit. The semantics, the WASI
model, the lifter and the WASI harness are F's, unchanged; what G adds is `Link.lean`, the link tooling and the
linking mode of the spec runner, which those runs do not use.

The official suite: 27,177 commands pass and 0 fail in each interpreter of the
single-module runner, the same as before; skipped, reported separately: 38,352. Axioms:
every module certificate, link certificate, frame contract and summary counted above
depends only on `propext`, `Classical.choice`, `Quot.sound`. Nothing in this workstream
uses `native_decide` or `bv_decide`.

### H. Rust: `wasm32-unknown-unknown` and `wasm32-wasip1`, allocator and panic paths

We froze both tracks by salted hash before lifting any program and kept all
builds of one program on the same side of the 80/20 split. A separate rule
fixed the third-party set in advance. The source benchmarks use `rustc` 1.97.
[Held-out evaluations](results/HELDOUT_TOUCHES.log) record their commits.

**Plain Rust.** The [Rust track](tracks/rust) contains 36 programs, 20
`no_std` and 16 with `std`. The examples include allocation, strings, vectors,
boxes, reference counting, dynamic dispatch, maps, formatting and panics.
We compare five builds of each program with V8 on generated vectors.

| split | run | modules | items | lifted | kernel-certified | agree with V8 | all three |
|---|---|---|---|---|---|---|---|
| dev | `c2-H-rust-dev` | 145 | 995 | 995 | 995 | 995 | **995 (100%)** |
| held-out, first touch | `c2-H-rust-heldout` | 35 | 230 | 230 | 230 | 230 | **230 (100%)** |

The development run covered 1,166,578 instructions, 95,234 equations and
15,920 vectors (728 traps). The held-out run covered 230,273 instructions,
19,207 equations and 3,680 vectors (57 traps). Every defined function has
a frame contract.

**Third-party Rust.** The first evaluation (`c2-H-rust-ood`) used eleven
independently compiled npm binaries [pinned by hash](tracks/rust/ood.json).
Without reference outputs we measure lifting and certification.

| modules | functions | lifted and certified | instructions | frame contract other than "anything" |
|---|---|---|---|---|
| 11 | 3,205 | **3,205 (100%)** | 507,568 | 2,645 (82.5%) |

A function reaching an unconstrained import, possibly through an indirect
call, may have only a trivial frame contract.

**Rust WASI.** The [Rust WASI track](tracks/rustwasi) contains 20 command-line
programs with three builds each. We vary arguments, environment, input streams
and files over 171 cases. We compare exits, traps, both output streams and
written files with Node and Wasmtime.

| split | run | modules | items | lifted | kernel-certified | agree with both runtimes | all three |
|---|---|---|---|---|---|---|---|
| dev | `c2-H-rustwasi-dev-01` | 48 | 408 | 408 | 408 | 407 | **407 (99.75%)** |
| held-out, first touch | `c2-H-rustwasi-heldout` | 12 | 105 | 105 | 105 | 105 | **105 (100%)** |

The dev builds contain 15,983 functions, 1,552,616 instructions and 138,641
equations. The held-out builds contain 3,922 functions, 339,778 instructions
and 31,650 equations. All functions have frame contracts for hosts meeting
the WASI interface contract. Without import assumptions, coverage is 4,600
functions on dev and 1,124 on held-out.

The `long` case of the unoptimized `w_alloc_stress` build needs about 190 s
on the model. It exceeded the original 120 s limit. All five cases of that
module agreed with both runtimes under a separate 900 s limit
(`c2-H-rustwasi-dev-01-slow`). The primary score stays at 407 / 408.

Allocator tests cover allocation, reallocation and a request the allocator
must refuse. Panic tests include invalid indices and slices, division by zero,
checked overflow, failed `unwrap` and `expect`, a second mutable borrow of a
`RefCell`, explicit panics, assertion failures, a panic hook and drop order.
Panics on these targets end in `unreachable`. The model agrees on the trap
and the output produced before it.

#### Push-button properties on the Rust track

The unit here is a function defined in a module, including internal library
code. An equivalence pair is the same named export in two builds of one
program. The lifting tests above measure execution on vectors. These proofs
are over symbolic inputs and carry the hypotheses described in section E.

We used the same four million simplification steps and 900 s timeout as E.
Each job ran two workers and stopped any Lean process above 7,000,000 kB of
resident memory. The [16 dev jobs](https://github.com/ANRGUSC/wasm2lean/actions/runs/50578411921)
kept all five builds together. Only after the dev results were frozen did the
[four held-out jobs](https://github.com/ANRGUSC/wasm2lean/actions/runs/50583338581)
start on clean checkouts. The collector checked the complete module and
comparison sets. A second local build matched all 180 SHA-256 hashes.
The table links give the unrounded run summaries.

| Property | [Dev](results/c2-H-rust-props-dev/summary.txt) | [Held-out, first touch](results/c2-H-rust-props-heldout/summary.txt) |
|---|---:|---:|
| Modules certified | 145 / 145 | 35 / 35 |
| Frame contracts | 10,841 / 10,841 | 2,179 / 2,179 |
| Loop-free functions attempted | 2,772 / 3,341 | 606 / 730 |
| Summary derived | 2,396 / 2,772 | 600 / 606 |
| Exact trap condition derived | 2,388 / 2,772 | 600 / 606 |
| Never traps, kernel only + BV | 378 + 16 | 151 + 1 |
| Other exact trap conditions | 1,994 | 448 |
| Exact out-of-fuel condition derived | 2,388 / 2,772 | 600 / 606 |
| Proposed bound proved sufficient | 2,353 / 2,772 | 578 / 606 |
| Functions with a loop in their own body | 2,133 | 442 |
| Loop proofs attempted | 25 | 19 |
| Unconditional / conditional / unproved loop safety | 22 / 2 / 1 | 16 / 1 / 2 |
| Export pairs across all builds | 1,990 | 460 |
| Pairs with a loop in a build or a looping callee | 1,454 | 319 |
| Equivalence on observations, loop-free | 299 / 536 (55.8%) | 82 / 141 (58.2%) |
| Whole-state equivalence, loop-free | 299 / 536 (55.8%) | 88 / 141 (62.4%) |

The summary, trap and fuel figures use the attempted set. In particular, the
35 dev functions with a remaining out-of-fuel test do not get an unconditional
termination claim. Stack and memory assumptions remain part of the statements.
A nonconstant trap predicate is an exact condition, and by itself does not
supply a reachable witness. Loop proofs establish safety only, with a
sufficient precondition when conditional. Loop equivalence was outside scope
on both splits.

**By build.** All includes every exported-function pair. The remaining
columns refer to loop-free pairs. Kernel and BV partition the observational
proofs by whether they require `bv_decide`. Data is a subset of these proofs
that assumes a segment is still in memory. Open counts residual proof goals.
Failed includes elaboration errors and interrupted Lean processes. Skipped
counts unattempted loop-free pairs. The last two columns partition whole-state
proofs independently. `wopt-O3` runs `wasm-opt -O3` on the unoptimized build.

Development at `eaa95b6` (290 module pairs)

| Builds | All | Loop-free | Kernel | BV | Data | Open | Failed | Skipped | State kernel | State BV |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| rustc-O0 / rustc-O1 | 199 | 50 | 4 | 20 | 3 | 16 | 10 | 0 | 4 | 20 |
| rustc-O0 / rustc-O3 | 199 | 50 | 4 | 20 | 3 | 21 | 5 | 0 | 4 | 20 |
| rustc-O0 / rustc-Os-lto | 199 | 50 | 6 | 20 | 5 | 18 | 5 | 1 | 6 | 20 |
| rustc-O0 / wopt-O3 | 199 | 50 | 17 | 14 | 0 | 4 | 15 | 0 | 17 | 14 |
| rustc-O1 / rustc-O3 | 199 | 71 | 53 | 1 | 0 | 5 | 12 | 0 | 53 | 1 |
| rustc-O1 / rustc-Os-lto | 199 | 56 | 44 | 1 | 0 | 5 | 5 | 1 | 44 | 1 |
| rustc-O1 / wopt-O3 | 199 | 51 | 6 | 13 | 0 | 18 | 14 | 0 | 6 | 13 |
| rustc-O3 / rustc-Os-lto | 199 | 56 | 38 | 0 | 0 | 6 | 11 | 1 | 38 | 0 |
| rustc-O3 / wopt-O3 | 199 | 51 | 6 | 13 | 0 | 18 | 14 | 0 | 6 | 13 |
| rustc-Os-lto / wopt-O3 | 199 | 51 | 6 | 13 | 0 | 17 | 14 | 1 | 6 | 13 |
| Total | 1,990 | 536 | 184 | 115 | 11 | 128 | 105 | 4 | 184 | 115 |

First held-out evaluation at `49384e7` (70 module pairs)

| Builds | All | Loop-free | Kernel | BV | Data | Open | Failed | Skipped | State kernel | State BV |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| rustc-O0 / rustc-O1 | 46 | 14 | 3 | 4 | 0 | 5 | 0 | 2 | 3 | 4 |
| rustc-O0 / rustc-O3 | 46 | 14 | 3 | 4 | 0 | 5 | 0 | 2 | 3 | 4 |
| rustc-O0 / rustc-Os-lto | 46 | 14 | 3 | 5 | 1 | 4 | 0 | 2 | 3 | 5 |
| rustc-O0 / wopt-O3 | 46 | 14 | 3 | 7 | 0 | 2 | 0 | 2 | 3 | 7 |
| rustc-O1 / rustc-O3 | 46 | 15 | 11 | 0 | 0 | 2 | 0 | 2 | 13 | 0 |
| rustc-O1 / rustc-Os-lto | 46 | 14 | 9 | 0 | 0 | 3 | 0 | 2 | 11 | 0 |
| rustc-O1 / wopt-O3 | 46 | 14 | 3 | 4 | 0 | 5 | 0 | 2 | 3 | 4 |
| rustc-O3 / rustc-Os-lto | 46 | 14 | 9 | 0 | 0 | 3 | 0 | 2 | 11 | 0 |
| rustc-O3 / wopt-O3 | 46 | 14 | 3 | 4 | 0 | 5 | 0 | 2 | 3 | 4 |
| rustc-Os-lto / wopt-O3 | 46 | 14 | 3 | 4 | 0 | 5 | 0 | 2 | 3 | 4 |
| Total | 460 | 141 | 50 | 32 | 1 | 39 | 0 | 20 | 56 | 32 |

**What limited coverage.** Of 569 loop-free dev functions outside the
automatic plan, 450 call a function without a summary, 76 have an indirect
call with too many possible targets, 42 exceed 64 paths and one is recursive.
Only 16 of 930 dev export pairs using the Rust standard library are loop-free
in both builds, compared with 520 of 1,060 `no_std` pairs. Of those loop-free
pairs the prover closes 11 and 288, respectively. All 299 proved pairs also
have a whole-state proof. Removing proofs with a data-segment hypothesis
leaves 288 of 536.

In 34 of the 36 dev modules with an elaboration error the first diagnostic
is the simplifier step limit. The other first diagnostics concern a failed
induction step for `find_first` in `n_iter` and an unsolved goal in `n_recur`.
Each file compiled again after excluding failed functions and their callers.
This recovered all 36 imports with 76 functions omitted and no additional
credit for the omitted functions. Among 41 module comparisons returning an
elaboration error, the first diagnostic names an unavailable theorem in
31 and a missing compiled file in four. The others report simplifier,
recursion or heartbeat limits. An open goal does not demonstrate a compiler
miscompilation.

**Lean did not finish.** On dev, `s_map` at O0 timed out. The
[watchdog](results/c2-H-rust-props-dev/watchdog.log) stopped four module
property checks (`s_map` O1 and O3, `s_text` O0, `n_fixed` wopt-O3) and five
comparisons (three for `n_enum`, two for `n_struct`). No prefix of a stopped
process's results counts. No held-out process hit the timeout or
memory limit. The dev jobs took 10,412 seconds of summed wall time
(longest job 2,950 seconds). The held-out jobs took 921 seconds summed
(longest 421 seconds). These times exclude runner setup and compilation of
the Rust inputs.

**First held-out evaluation.** Of the 124 unattempted loop-free functions,
112 call a function without a summary and 12 exceed the path cap. Six of
seven module files with an elaboration error first hit the simplifier limit.
The other file includes failed induction steps for `is_prime` and `isqrt` in
`n_gcd` at Os-LTO. Their counterexamples refute proposed loop invariants.
They do not establish a trap from a reachable input. Recompiling the seven
files without 11 functions recovered their imports.

Of the 141 loop-free comparisons, 20 for `chain` and `dispatch` lack a
summary for a callee. The other 39 open observation goals are in `s_num`
(20), `n_arith` (11) and `n_traits` (8). The observation tactic rewrites
the projected summaries (`obsx`). The state tactic uses the full summaries
(`sx`) and starts corresponding globals equal. It closes the same 82 pairs
plus six more, all kernel only, comparing `f32_mix` and `rounding` across
the three pairings of O1, O3 and Os-LTO in `s_num`. The projected goals leave
floating-point expressions open. We retain the two direct proof counts
separately. Excluding the one data-dependent proof leaves 81 observational
and 87 whole-state results.

**Separate resource experiment on development examples.** The
[six extra runs](https://github.com/ANRGUSC/wasm2lean/actions/runs/50581610079)
used the same byte hashes and one worker per job. Four repeated the stopped
module checks at 11,000,000 kB and all four again exceeded the cap. Two
others doubled the simplifier limit to eight million steps, keeping the
original memory cap. Neither recovered additional summaries, decisions or
sufficient bounds. Each cell gives the primary count followed by the count
in the experiment. [Raw records](results/c2-H-rust-budget-probes/results.json)
include the exact temporary change and process logs. This experiment
contributes no additional passes to the tables above.

| Dev module | Change | Tried | Summaries | Trap conditions | Sufficient bounds |
|---|---|---:|---:|---:|---:|
| `n_fixed/wopt-O3` | 11M kB | 11 | 0 → 0 | 0 → 0 | 0 → 0 |
| `n_iter/rustc-O0` | 8M steps | 112 | 109 → 109 | 108 → 108 | 105 → 105 |
| `n_sort/rustc-O0` | 8M steps | 74 | 69 → 69 | 70 → 70 | 62 → 62 |
| `s_map/rustc-O1` | 11M kB | 18 | 0 → 0 | 0 → 0 | 0 → 0 |
| `s_map/rustc-O3` | 11M kB | 16 | 0 → 0 | 0 → 0 | 0 → 0 |
| `s_text/rustc-O0` | 11M kB | 119 | 0 → 0 | 0 → 0 | 0 → 0 |

Use `python3 bench/rust_report.py dev` or `heldout` to recompute the by-build
tables. Add `--verify-binaries` with the relevant binaries built. The
[development](results/c2-H-rust-props-dev/results.json) and
[held-out](results/c2-H-rust-props-heldout/results.json) reports give the
hypotheses and verdicts for each export.

#### Regression of workstream H

The [initial seven steps](results/c2-H2-regression/REGRESSION.md) passed
after merging E. Following the proof-reporting changes in `eaa95b6`,
[all 13 default regression steps](results/c2-H3-regression/REGRESSION.md)
passed. The run used 3,756 seconds of summed wall time and 7,476 CPU seconds.
Peak single-process RSS was 3,456 MB.

| Test | Result |
|---|---|
| Controls and stress cases | 112 / 112 as expected |
| Memory and trap state | In-place growth by 4,096 pages and six runners agreeing on 163 steps in 27 cases |
| Core suite, direct and CPS | 27,177 passed, zero failed and 38,352 skipped in each |
| Original corpus, dev and held-out | 1,133 / 1,133 and 228 / 228 |
| Generated cases | 1,348 / 1,348 |
| Floats, dev and held-out | 1,049 / 1,049 and 266 / 266 |
| Third-party functions | 423 / 427 certified |
| Stack-free summaries, dev and held-out | 595 / 1,251 and 78 / 235 |

These runs used the original split and the same Lean toolchain. The Zig
compiler embedded different path lengths in the 42 `zigcc-O2` float binaries.
Only the byte sizes differed in the rebuilt manifest. The tracked manifest
is unchanged. The reported Rust property runs used the same binary hashes
on the runners and in the local rebuild. The counts for the original lifting
and runtime tracks above remain the original measurements.

### I. Using wasm2lean

#### Command line and tutorial

The [tutorial](../docs/TUTORIAL.md) starts with six C functions compiled at
`-O0` and `-O1`. Lean accepts the decode theorem and the equations for all
six. The property command proves guarded division safe, gives the exact input
test for a trap in unguarded division, and proves trap-freedom of the Euclidean
algorithm without claiming termination. It leaves the memory-writing loop
in `fill` open. The build comparison proves all four loop-free export pairs
equivalent, including their state. Two examples of user-written theorems
use only the standard axioms and a third illustrates the additional native
evaluation dependency.

| Command | Scope |
|---|---|
| `lift` | Generate Lean source for the module or selected functions. |
| `check` | Check the selected equations, decode theorem, coverage and axiom audit. Write an importable compiled root on success. |
| `prove` | Ask for a frame, absence of a trap, a termination bound, or all three. |
| `equiv` | Compare exports in two binaries. Observations and whole state have separate verdicts. |
| `lean` | Run a Lean file and classify declarations named by `#print axioms`. |
| `link` | Construct and check a program with several modules. |
| `wasi-run` | Run the model, returning the program's exit status. |

Use `python3 -m wasm2lean` from the repository root or install the package
locally with `pip install -e .`. For proof requests, status 0 indicates success,
1 indicates an unmet request and 2 indicates a command-line usage error.
For `equiv`, the exit status reflects observational equivalence. Whole-state
proofs have their own verdicts and hypotheses, even when the corresponding
observational proof remains open.
A missing proof may be out of scope, unfinished, or an open condition.
Failure alone gives no counterexample. `check --report FILE` records the
selected function indices or whole-module scope. A control selects a supported
export, then requests the entire module containing an unsupported `data.drop`.
The second check must fail and the earlier importable root must disappear.

#### Independent checking

`leanexport` exports the compiled environment, including Lean's library,
the semantics and the generated certificate. The independent Rust checker
nanoda accepts only the three permitted axioms. Counts include the library
and overlap across runs. These tests check derivations from the same formal
definitions. They cannot establish that the definitions capture every detail
of WebAssembly.

| Module | Declarations checked | Export s | Type check s | Result |
|---|---:|---:|---:|---|
| [Tutorial](results/c2-I-nanoda-tutorial/nanoda.json) | 189,912 | 33.0 | 39.3 | Accepted |
| [64 KB generated](results/c2-C3-nanoda-large/nanoda.json) | 204,199 | 54.3 | 191.8 | Accepted |
| [256 KB generated](results/c2-C3-nanoda-large/nanoda.json) | 247,230 | 56.0 | 390.1 | Accepted |
| [1.28 MB generated](results/c2-I-nanoda-1m/nanoda.json) | 476,639 | 63.2 | 599.4 | Accepted |

For the largest check, a second compilation reproduced the [SHA-256
digest](results/c2-I-nanoda-1m/input.sha256) of the 1,276,455-byte binary.
Lean accepted 54,036 equations and the decode certificate across 99 files.
The [audit](results/c2-I-nanoda-1m/kernel.log) covered 116,439 theorems
from 7,742 functions. The independent checker read a 1,456,909,671-byte
export of this environment.

The checker reported a pretty-printing warning about displaying axioms on
the successful exports, with zero type-checking errors. Both [negative
controls](results/c2-I-nanoda-controls/nanoda.json) were refused. One
declaration depends on `sorryAx` and the other uses a native evaluation axiom
introduced by `native_decide`. An export failure, an unrelated error or a
killed process no longer counts as a successful refusal. The [independent
run](https://github.com/ANRGUSC/wasm2lean/actions/runs/50579155360) used
two checker threads.

#### Regression and CI

Every push and pull request runs [the fast suite](../bench/ci.sh). It builds
the library and four runners, checks the CLI and reporting logic, runs the
core suite under both interpreters, tests memory growth and trap state, runs
the negative controls and stress cases, and replays the tutorial. The full
regression, Rust properties, large modules and independent checks have
separate workflows that can be started manually. Fresh run names isolate
benchmark results from committed reports.

The full regression runs 31 steps in 17 groups. Three runs exercised the
lookup and equation-file changes. The second includes H's Rust evidence,
and the third includes H's separate reporting of assumptions for each
equivalence proof. Wall time below sums the steps, many of which ran
concurrently. Peak memory is the largest RSS of a single process.

| Run | Steps passed | Wall seconds | CPU seconds | Peak MB | Individual changes |
|---|---:|---:|---:|---:|---|
| [Preliminary, ad05520](results/c2-I-regression/REGRESSION.md) | 30 / 31 | 29,134 | 60,406 | 7,173 | [None](results/c2-I-regression/comparison.txt) |
| [Rust evidence, a0bc07b](results/full-50584470611-regression/REGRESSION.md) | 30 / 31 | 27,733 | 56,960 | 7,174 | [One gain, zero losses](results/full-50584470611-regression/comparison.txt) |
| [Final H merge, 72bc76b](results/full-50593723134-regression/REGRESSION.md) | 30 / 31 | 25,782 | 53,052 | 6,145 | [None](results/full-50593723134-regression/comparison.txt) |

All three runs reproduced the original corpus equivalence proofs for
1,018 / 1,060 loop-free development pairs and 126 / 141 held-out pairs.
Both interpreters passed 27,177 core commands and both linking interpreters
passed 27,590. All four had zero failures. The controls covered 110 cases
and four stress tests. The trap suite detected all 13 deliberately incorrect
variants and passed on the unchanged model.

The strict WASI check requires all 62 held-out cases. The kernel accepted
all 62, and 58 agreed with both runtimes. The four disagreements are
`c_stat`, built with WASI SDK `-O2` and Zig CC `-Os`, each with and without
data. The model gives the directory size as zero. Both runtimes report
the host filesystem's value. This is the same gap as in section F.

The [item comparison](campaign_totals.py) checks the module and item names,
build configuration and vector counts before comparing lifting, certification
and agreement separately. It covers 20,688 items and 62,064 verdicts per run.
The 3,359 held-out generated exports are outside these regression steps.
On the second run only, the unoptimised Rust WASI allocator's `long` case
finished within 120 seconds. Both reference runtimes agreed with it.
That [repeat](results/full-50584470611-rustwasi-dev/summary.txt) scored
408 / 408. The [final run](results/full-50593723134-rustwasi-dev/summary.txt)
and the campaign table both record 407 / 408.

The rows marked “uncommitted changes” reflect rebuilt manifests. Compared
with the tracked files, 42 float builds, 20 WASI builds and six linked
submodules changed byte counts. The linking group also regenerated its
fuzz inputs from seed 0. The input lists and split assignments for the
seven tracks stayed fixed. See the manifest diffs and logs from the
[first](https://github.com/ANRGUSC/wasm2lean/actions/runs/50578708530),
[second](https://github.com/ANRGUSC/wasm2lean/actions/runs/50584470611)
and [third](https://github.com/ANRGUSC/wasm2lean/actions/runs/50593723134)
runs. Every held-out repeat is in the [touch log](results/HELDOUT_TOUCHES.log).

To check the published run locally, use the following commands. The first
reports losses relative to the original results. The second recomputes
all 31 decisions from the logs and exits with status 1 for the WASI miss.

```sh
python3 bench/campaign_totals.py --compare full-50593723134
python3 bench/regress.py --name full-50593723134 --recheck
```

For a fresh workflow run, extract each artifact into its own
`regression-GROUP` directory under `ARTIFACTS`. Run
`python3 bench/collect_regression.py ARTIFACTS --name full-RUN_ID`
with the numeric workflow run ID. The collector checks commands, revisions,
held-out entries and step coverage before combining the results.

### Not done

#### Semantics and independent checking

- The official suite skips unsupported features with reasons. (SIMD was added later:
  see [Campaign 6](CAMPAIGN6.md).) The missing features at this point include SIMD
  and `v128`, threads and atomics, exception handling,
  GC, typed function references, memory64, multiple memories, tail calls,
  extended constant expressions and most reference types.
- The core model lacks `memory.init`, `data.drop`, `elem.drop`, the table
  instructions `get`, `set`, `grow`, `size`, `fill`, `copy` and `init`, and
  `externref` tables. Decoding alone provides no execution guarantee. (Added later, with
  extended constant expressions: see [Campaign 6](CAMPAIGN6.md).)
- No validator covers the 2,265 `assert_invalid` commands (added later, see
  [Campaign 6](CAMPAIGN6.md)). NaN payloads
  have only the constraints of the host-oracle model. The CPS executable
  copies memory on each store. The direct interpreter writes in place.
- Independent checking covers four environments, the tutorial and three
  generated modules of approximately 64 KB, 256 KB and 1.28 MB. The other
  campaign certificates were checked only by Lean's kernel. We did not
  run `leanchecker` or `lean4lean` for this campaign.

#### Host, WASI and linked programs

- The 14 missing WASI preview 1 calls are `fd_allocate`, `fd_fdstat_set_rights`,
  `fd_filestat_set_times`, `fd_renumber`, `path_filestat_set_times`,
  `path_link`, `path_readlink`, `path_symlink`, `poll_oneoff`, `proc_raise`
  and the four `sock_*` functions. There is one preopened directory. Symbolic
  links, rights and timestamps are outside the model. (Added later, in a second model:
  see [the WASI host](#the-wasi-host-in-one-place-issue-6).)
- Four held-out `c_stat` cases disagree on directory size. The model assigns
  zero and the reference hosts expose their filesystem value. In the official
  WASI tests, 20 of 72 programs call an unmodeled function and 12 encounter
  other gaps. The Component Model and WASI 0.2 and 0.3 remain open.
- In `global_chain`, one instance imports a global under two names. Its
  equations lack the required connection to the linked program, costing four
  dev cases. Four more cases in `bulk_shared` require missing bulk memory
  instructions. External memories, tables and globals are fresh and zeroed.

#### Property proofs

- The original development corpus has 1,370 comparisons involving loops.
  None received a build-equivalence attempt. Loops have no automatic
  termination bound, full summary or exact trap condition. Automatic loop
  safety handles a restricted class without nesting or memory access.
- Recursion, imports and certain indirect calls remain out of scope. The
  automatic approach excludes imported or host-managed tables, tables with
  over 256 entries and dispatch to more than 16 possible functions.
- A single memory represents both builds. Symbolic reads of lookup tables
  leave 16 dev comparisons open. The state theorem cannot omit a scratch
  region moved to a fixed address by the optimizer. An input pointer may
  alias it in 15 held-out pairs. This leaves the first held-out observation
  score below the 95% target.
- Stack-free summaries lack a separation hypothesis for an address computed
  from a loaded value, as in `ringbuf`. Section E lists the remaining open
  comparisons, including path and resource limits.

#### Rust

- The properties refer to the emitted Wasm. They do not establish equivalence
  to a Rust source semantics. The Rust WASI track covers lifting, frames
  and execution tests. The additional automatic proofs cover plain Rust.
- The Rust observation tactic leaves 237 of 536 loop-free dev comparisons
  and 59 of 141 held-out comparisons unproved. Another 1,454 dev and 319
  held-out pairs involve loops. Section H distinguishes unattempted proofs,
  resource limits and residual goals.
- Unwinding, custom allocation failure handlers and `wasm32-wasip2` are
  untested. One unoptimized Rust WASI dev case exceeds the 120 s time limit.
  The longer rerun leaves the first score unchanged.

#### Scale and distribution

- The largest complete run here covers the 2,478,606-byte resvg binary.
  There is no general bound on the memory or time needed for other modules.
  Eleven Rollup functions lack complete certificates. The third-party
  scaling set has no runtime oracle. The first Tree-sitter attempt ran out
  of memory before the equation-file change.
- No PyPI package or published Lean build cache is available. The CLI is
  the supported interface. Python internals can change. Routine CI runs the
  fast subset. The long benchmarks require an explicit run.

## The WASI host in one place (issue #6)

[docs/WASI_SEMANTICS.md](../docs/WASI_SEMANTICS.md) states what the host means and what
is not modelled. `WasiFull.host` covers all 46 functions of preview 1 and is built on
`Wasi.host`, which stays as it was. These runs compare programs with Node 22 and
wasmtime 45. They are tests, not proofs.

| Measure | `Wasi.host` | `WasiFull.host` |
|---|---:|---:|
| Official WASI suite, agrees with both runtimes (the runtimes agree with each other on 59) | 50 / 72 | 59 / 72 |
| Official WASI suite, the test's own expectation (Node 59, wasmtime 71) | 51 / 72 | 71 / 72 |
| WASI development set, programs run, not lifted again | 292 / 292 | 292 / 292 |
| Rust WASI development set, the same (the missing case reaches the limit of 120 s) | 407 / 408 | 407 / 408 |
| Linked programs, development set, agree with both runtimes | not run | 261 / 261 |
| Random file-system programs: calls on which Node and wasmtime agree and the model does not | not run | 0 of 244,138 (9,000 programs, new seeds) |

The official suite is not an unseen set: both models were improved against it. The
held-out sets were not run for this change.

On the linked programs, 258 of the 261 also have complete certificates. The other three are
runs of `global_chain`, where one instance imports a global under two names. This is the known
gap and has nothing to do with the host.

**Official core suite** on the same revision: 54,198 of 65,529 commands pass in each
interpreter, 59,668 on the linking semantics, 0 fail in all three. The issue asked for 27,177.
Skipped commands, by reason:

| Reason | Each interpreter | Linking semantics |
|---|---:|---:|
| depends on a module that was skipped | 5,487 | 189 |
| module that imports from another instance | 161 | 0 |
| memory64 | 1,996 | 1,996 |
| text format only | 1,284 | 1,284 |
| several memories | 891 | 891 |
| garbage collection | 778 | 778 |
| typed function references | 445 | 445 |
| exceptions | 103 | 103 |
| other features out of scope | 174 | 174 |
| instruction without semantics | 11 | 0 |
| refused by the decoder | 1 | 1 |
| **Total** | **11,331** | **5,861** |

**Trap regression.** `trap-store` has 28 cases and 165 steps. The WASI cases run on both models, except one that calls `poll_oneoff`. The mutation
test had stopped working: 5 of its 13 wrong semantics no longer compiled, because the proofs
about linking break on them, and it was not part of CI. It now has 16, all of them build, and
the regression notices all 16. Both run on every push.

Development runs: [tracks](https://github.com/ANRGUSC/wasm2lean/actions/runs/51873479969),
[random programs](https://github.com/ANRGUSC/wasm2lean/actions/runs/51876793132),
[the subset that CI repeats](https://github.com/ANRGUSC/wasm2lean/actions/runs/51875011595).
