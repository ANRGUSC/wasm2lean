# What has no semantics here, and what the tool does then

wasm2lean covers WebAssembly 2.0 on one 32-bit memory. This page lists what lies outside, or is
modelled only in part. The rule: **a gap is reported, never guessed.** The exceptions we know of are in the row on several memories and
under [Execution](#execution). There are five ways of reporting a gap.

| Answer | What you see | What is still true |
|---|---|---|
| **refused** | `invalid or unsupported WebAssembly: …`, exit status 1, no Lean file | nothing is claimed |
| **partial** | the function is lifted up to the instruction, which becomes the leaf `.unsupported`; `check` says `NOT certified`, exit status 1 | the kernel accepts the equations, and they say that this path has no meaning here; other functions can be certified alone with `--func` |
| **embedder** | lifted and certified as a call to whoever manages the tables | the equation holds for every host. A host that leaves the tables private answers `.unsupported`; the linking semantics carries the instruction out |
| **conditional** | `CONDITIONAL`, `PROVED UNDER A CONDITION`, or hypotheses listed with the theorem | the theorem, for whoever proves the hypotheses |
| **not attempted** | `NOT ATTEMPTED`, with the reason | the lifted equations; no property |

`python3 bench/test_unsupported.py` runs every case that is named in code font in the last column of
the next two tables, through the lifter, the kernel and the interpreter. CI runs it on every push.

## WebAssembly features

| Feature | Answer | Case |
|---|---|---|
| Relaxed SIMD | partial | `relaxed-simd` |
| Threads: atomic instructions, fences | partial | `atomic-load`, `atomic-fence` |
| Threads: shared memories | refused | `shared-memory` |
| Tail calls | partial | `return-call`, `return-call-indirect` |
| Exceptions: tags, `throw`, `try_table` | refused | `exceptions` |
| Garbage collection: struct, array and recursive types | refused | `gc-types` |
| Typed function references: `call_ref` and the rest | refused | `call-ref` |
| 64-bit memories and tables | refused | `memory64`, `table64` |
| Several memories: a load or store that names a memory by index (even memory 0 in the long form), any other instruction on a second memory | refused | `second-memory-load`, `second-memory-size` |
| Several memories: declared, but never used by the code | certified, for the first memory; `--valid` says `unknown`, and `link` refuses the module. **Known fault:** the simple start state `Run.initStore`, which `w2lrun` and `wasi-run` use, writes the data segments of a second memory into the first | the answer of `link` is `LinkError.shape` in [Link.lean](../lean/Wasm2Lean/Link.lean) |
| Custom page sizes | refused | `custom-page-size` |
| Wide arithmetic | refused | `wide-arithmetic` |
| A table with an initial value for its entries | refused | `table-initializer` |
| An element segment that reads a global | refused | `segment-of-globals` |
| Component Model, WASI 0.2 and 0.3 binaries | refused (`bad magic/version`) | |
| More than 50,000 locals in a function | refused, as in the engines | |

Supported, because it is often asked: every fixed-width SIMD instruction (`fixed-width-simd`), extended
constant expressions (`extended-constants`), multi-value, sign extension, saturating truncation,
bulk memory, reference types as values.

Of the 65,529 commands of the official test suite, 59,668 pass on the linking semantics, none fails
and 5,861 are skipped. The reasons for skipping are the rows above (64-bit memories 1,996, several memories 891,
GC 778, function references 445, exceptions 103, extended constants inside such modules 6, others 168), tests of the text
format (1,284), tests that depend on a skipped module (189) and one refused module. On a single
instance 54,198 pass, and the tests that need a second module are skipped too.
`python3 bench/regress.py --steps spec,spec-cps,spec-link` prints both counts.

## Tables and indirect calls

| Case | Answer | Case |
|---|---|---|
| `table.*`, `elem.drop`, `memory.init`, `data.drop` | embedder | `table-set`, `memory-init` |
| `call_indirect` through table 0 that only its own constant segments write | full semantics, if the host leaves the table alone | `private-table` |
| `call_indirect` through another table, an imported one, or one filled at a computed offset | embedder | `second-table`, `imported-table` |
| A table that is exported | the single-module theorems assume `host.indirect = none`: that nobody outside writes to it. Use `link` when another module does | |
| Property proofs (`prove`, `equiv`) through a table of more than 256 entries, to more than 16 targets, or to a target without a summary | not attempted | `MAX_TABLE`, `MAX_TARGETS` in [props.py](../wasm2lean/props.py) |
| Fuel bounds with `prove terminates --managed-table` | conditional on a host that manages the table and never runs out of fuel | [RUST_COVERAGE.md](RUST_COVERAGE.md#choosing-the-table-model) |

## Execution

- **Fuel.** Every invocation has a budget, and `.oof` is a possible result. A theorem without a bound on
  fuel says nothing about termination. The stack of an engine is not modelled: deep recursion that makes an
  engine trap runs out of fuel here, or returns.
- **Growing.** `memory.grow` succeeds whenever the maximum allows it, and `table.grow` up to 10,000,000 entries.
  Engines may refuse earlier.
- **NaN bits.** Where the standard leaves them open they are a parameter of the host (`host.nan`), and theorems hold
  for every choice.
- **Instantiation.** Lifted equations are about invoking a function in a given state, for every state. That
  the module *starts* in a certain state (data segments, start function) is stated by the linking semantics
  (`Link.instantiate`) and by the runners, not by `check`. The `cat` theorem, and `NAMESPACE.sound` from `check --valid`
  when the module imports no function or only WASI ones, name the simpler `initStore` of [Run.lean](../lean/Wasm2Lean/Run.lean).
  It does not run the start function.
- **Limits of `initStore`.** Here a gap is *not* reported. A data segment that does not fit in memory loses the bytes
  outside, where WebAssembly refuses to start the module. An imported
  global starts at zero, and a constant expression that cannot be evaluated counts as zero. The `cat` binary has none
  of these: one memory, no imported global, no start section, and segments that fit.
- **Element segments.** With a private table (`host.indirect = none`), `call_indirect` does not check that the element
  segments fit. Functions past the end of the table stay callable, where WebAssembly refuses to start the module. This is in
  the semantics, so it also affects lifted equations.
- **Invalid modules.** Neither decoding nor running validates a module, so an invalid one can return an ordinary value.
  `check --valid` proves validity. For the `cat` binary, it rests on V8 accepting the file.
- **Fidelity.** That the Lean definitions are WebAssembly is tested against the official suite, V8 and wasmtime.
  There is no proof of equivalence with the official specification.

## Linking

- Modules are instantiated in order, and an import is bound to an *earlier* instance. There are no cycles.
- An import whose module name belongs to no instance goes outside: a function to the external host, a memory,
  table or global to a fresh one filled with zeros.
- An import that does not match the export (kind, type, declared limits) makes `link` fail, with the import named.
- A linked program can call WASI; every other host function is an unknown for which theorems quantify.

Tests: `bench/regress.py --steps link`, and the controls in `bench/controls.py`.

## WASI

[WASI_SEMANTICS.md](WASI_SEMANTICS.md) has one row for each of the 46 functions of preview 1, the cases where Node and
wasmtime disagree, and what remains open. In short:

| Case | Answer |
|---|---|
| Under `WasiFull.host`, which `wasi-run` uses: 40 functions have a model, some a partial one; `proc_raise`, `fd_fdstat_set_rights` and the four `sock_*` always return an error | runs; the error is that of wasmtime |
| Under `Wasi.host`, which the command proofs name: the 12 functions beyond its 34 | `unsupported`, with the import named |
| An import from `wasi_snapshot_preview1` that preview 1 does not have, or from any other module | `unsupported` in `wasi-run`, exit status 2; `check` certifies the module for every host |
| Frame contracts of a module that imports one of those 12 functions | proved, with "anything may change" for these calls |
| Sockets, several preopened directories, rights beyond reading and writing, permissions, a full disk, other processes | not modelled |

Tests: the steps `wasi-suite`, `wasi-suite-base` and `wasi-fuzz` of `bench/regress.py`.

## Rust

| Case | Answer |
|---|---|
| `wasm32-unknown-unknown` and `wasm32-wasip1`, `panic = "abort"` | the tracks `rust` and `rustwasi` |
| Unwinding (`panic = "unwind"` with WebAssembly exceptions) | refused: such a binary has a tag section |
| `wasm32-wasip1-threads` | refused: shared memory |
| `wasm32-wasip2` and components | refused |
| Handlers for a failed allocation | not covered by a track; the code is lifted like any other |
| Fuel bounds | 3,377 of 4,071 functions of the frozen cohort without a condition, 694 more only with `--managed-table`; see [RUST_COVERAGE.md](RUST_COVERAGE.md) |

## The lifter and the provers

| Limit | Answer |
|---|---|
| `prove no-trap` and `equiv` on recursion, calls of imports, table instructions, or more than 64 paths through a function | not attempted, with the reason |
| `prove terminates` on loops, recursion, calls of imports and indirect calls | not attempted, except indirect calls with `--managed-table` or through a small static table |
| Loops: `prove no-trap` handles loops that are not nested, in a function without memory access | not attempted. The equations `fN.nK.eq_succ` are where a proof by hand starts |
| Comparing two builds with loops or recursion | not in `equiv`. The sweep of [Campaign 8](../bench/CAMPAIGN8.md) proves agreement if both runs finish for <!-- c8:dev:looping:to S4 -->1,013 / 2,824 development and <!-- c8:holdout8:looping:to S4 -->148 / 1,085 first-seen pairs, in three classes of different strength; the others are open, with the reason |
| In that sweep: termination or a fuel bound of either build | never claimed |
| In that sweep: a loop in one build where the other has none that the search can match; a recursive call against a loop; constant data at different addresses; an array on the stack that is indexed with a variable | open |
| A proof that needed `bv_decide` | proved, and always reported as `NOT kernel only` |
| Equivalence of two builds that use a stack frame | proved under the listed hypotheses on the stack pointer (`hsp`, `hmem`) and the data segments |
| Large modules | no fixed limit, and checking is never skipped. The largest module checked is resvg, 2.48 MB. A timeout or lack of memory ends as `NOT certified` |
