# Release notes

## 0.3.0 (not released yet)

The first release. Before it there were development versions only, so these notes cover the whole
tool and mark what is new since the measurements of Campaign 2 (December 20, 2026).
Every number here has a row in the [evidence ledger](docs/EVIDENCE_0.3.md), with the run it comes from.

### What it does

wasm2lean turns the bytes of a WebAssembly file into Lean 4 equations about typed bit-vectors, and
Lean's kernel checks that the bytes decode to the stated module and that the equations describe its
execution. On top of that it proves properties of exports, compares two builds, links several
modules, and runs WASI programs on the model.

### Proved, with no open condition

Checked by Lean's kernel with its three standard axioms only.

- **A whole program (new).** `cat` of uutils coreutils, one exact 0.13.0 binary compiled from Rust: for every
  finite input, started with no arguments and an empty environment in the WASI model, it
  returns normally with exactly its input on standard output, for every fuel budget above a stated bound.
  A second, independent checker accepted the whole proof. [What it assumes](docs/ADOPTION.md).
- **Valid modules do not go wrong (new).** A module that passes the validator never reaches the outcome
  `invalid`: alone or linked, if the host answers its imports with values of the declared types; on the WASI model,
  if it imports the functions with their standard types. `check --valid` and `link --valid` prove it for a file.
- **Two interpreters are one.** The interpreter that runs programs equals the reference definition.
- **Frame contracts.** What a function may change: proved for every host, and for WASI modules for every host that
  keeps the interface contract. They hold for traps and exits too.
- **Fuel bounds for Rust (new).** 3,377 of 4,071 functions of the frozen cohort cannot run out of fuel above a
  stated budget. This allows traps.
- **Vectorised code (new).** clang's four-lane sum loop computes the sum of its array, for every length, if the array lies inside the memory.

### Proved under stated conditions

- **Build comparisons.** On loop-free pairs of the original corpus, 1,018 of 1,060 development and 126 of 141
  held-out pairs give equal observations, under hypotheses on the stack pointer and sometimes on data
  segments. 286 of the 1,018 use `bv_decide`, which trusts native evaluation. On Rust the counts are 299 of 536 and
  82 of 141, conditional and native proofs included; 164 of 677 need neither.
- **Indirect calls.** `prove terminates --managed-table` gives bounds that hold for a host that manages the table and
  never runs out of fuel.
- **Loops.** See [Campaign 8](#comparing-loops).

### Only tested

- That the Lean definitions are WebAssembly: the official suite (59,668 of 65,529 commands pass, none fails,
  5,861 skipped with a reason), V8 and wasmtime on the corpora and on random operands and programs.
- That the WASI model behaves like a real host: against Node and wasmtime on programs, on the official WASI
  suite (71 of 72 tests meet their own expectation) and on random file-system calls.
- That the validator agrees with `wasm-tools` on mutated modules.

### New since Campaign 2

- Every fixed-width SIMD instruction; `table.*`, `memory.init`, `elem.drop`, `data.drop`, references as values;
  extended constant expressions.
- A validator, and its soundness.
- All 46 functions of WASI preview 1, with links, file times and access modes, in a second model `WasiFull`. The
  first model of 34 functions is unchanged, and the two provably agree when those features are off.
- Traps and exits keep every write made before them, at every level of a linked program.
- `setup`, `quickstart`, `wasi-run --report`, claim and source pins, `--require-kernel`, an installable wheel.
- Reproducible builds of the wheel and the source distribution.
- [The list of everything without a semantics](docs/UNSUPPORTED.md), tested in CI.

### Comparing loops

To be filled in when Campaign 8 is merged and frozen, from its page and nothing else: the three classes apart, held-out
numbers next to development ones, missed marks named.

### Known limits

[docs/UNSUPPORTED.md](docs/UNSUPPORTED.md) is the complete list. Those that matter most:

- WebAssembly here means the project's Lean definitions. There is no proof that they equal the official specification.
- Tail calls, atomics and relaxed SIMD end in an `unsupported` leaf. Exceptions, GC, 64-bit memories and the Component
  Model are refused.
- Termination of loops, and properties of loops that use memory, are not proved automatically.
- The `cat` theorem covers one binary and one way of calling it: no options, file arguments, environment or I/O errors.
- No person outside the project has reviewed the definitions or the statements. Reviews so far were made by separate AI
  agents and are labelled so.

### Open or missed

- Of 24,047 benchmark items in Campaign 2, 13 failed. Later repeats closed four (WASI held-out, 58 of 62, now 62 of 62) and the
  `bulk_shared` cases. `global_chain` stays open, and one Rust
  case passes only if the machine is fast enough for its time limit.
- The held-out comparisons of builds missed their target of 95%, with 89.4%.
- 694 Rust functions have no unconditional fuel bound.
