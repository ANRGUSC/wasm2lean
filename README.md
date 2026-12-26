# wasm2lean

wasm2lean turns a compiled WebAssembly file into Lean 4 equations over typed
bit-vectors. The Lean kernel checks that the bytes decode to the stated module
and that the equations describe its execution under the project's Wasm semantics.
The Python lifter produces proposed proofs. You can inspect the generated Lean,
ask for properties of exports, or compare two builds of the same source.

Start with the [six-function tutorial](docs/TUTORIAL.md). It proves that a
guarded division never traps, gives the exact trap condition for ordinary
division, and compares two optimization levels.

## Try version 0.3

On Linux or WSL, install Python 3.9+ and [elan](https://github.com/leanprover/elan).
Run these commands from the checkout. The first setup builds the bundled
Lean library and runners. The example creates its own Wasm file and needs
no C or Rust compiler.

```sh
python3 -m venv .venv
. .venv/bin/activate
python3 -m pip install .
wasm2lean setup
wasm2lean quickstart -d my-example
```

The example checks [Answer.returns42](docs/tutorial/Answer.lean) against
the generated equations. It proves that the export returns 42 for any
positive fuel budget and preserves memory and the host world. The new
`my-example` directory contains the exact bytes, generated Lean files,
proof and JSON report. Omit `-d my-example` for a fresh temporary directory.
After installation you can work outside the checkout. To replay the proof
from the directory that contains `my-example`, run

```sh
wasm2lean lean my-example/Answer.lean -d my-example/cert --require-kernel Answer.returns42
```

For your own module, replace `program.wasm` with the path to the file.

```sh
wasm2lean check program.wasm --keep-custom -d cert --report lift.json
wasm2lean prove terminates --exports program.wasm -d bounds --report bounds.json
```

| Question | What to check |
|---|---|
| Did Lean accept the exact bytes and selected equations? | Require exit code 0 from `check`, `check.certified` true and the intended scope in the report. |
| Is the module valid WebAssembly, and what does that buy? | `check --valid` proves in the kernel that the decoded module passes the validation rules (`NAME.valid`) and that it therefore never reaches the outcome `invalid` when it runs (`NAME.sound`). `link --valid` does the same for a linked program. Traps and `unsupported` stay possible. |
| Can I replay a reviewed claim? | [Pin the input, generated sources, and theorem](docs/CERTIFICATE_REPLAY.md). |
| Can this export run out of fuel? | For eligible acyclic code, `prove terminates` certifies a call-depth bound over the decoded module. Traps and unsupported results still count as completing within the budget. |
| Which Rust functions have an unconditional fuel bound? | The [Rust coverage report](docs/RUST_COVERAGE.md) records 3,377 of 4,071 frozen functions. It separates those proofs from conditional bounds for host-managed tables and from trap freedom. |
| Can I compare two builds with loops? | Not with `equiv`. A separate [checker, verified in Lean](bench/CAMPAIGN8.md), proves that the two builds agree **if both runs finish**. On programs it had never seen it proves equal results and memory for <!-- c8:holdout8:looping -->109 / 1,085 (10.0%) of the pairs, and <!-- c8:holdout8:looping:S3 -->26 / 1,085 more outside the stack frames, under a premise about the stack. Another <!-- c8:holdout8:looping:S4 -->13 / 1,085 leave out the runs in which the debug build does not return. Proofs that also bound the fuel exist for [a few pairs](bench/loop-frozen/README.md#automatic-proof-sweep). |
| Does a whole program implement its intended behavior? | This requires a separate theorem about the guest. The [Rust/WASI cat case study](docs/ADOPTION.md) proves this for one program: `cat` of uutils coreutils (Rust, one exact binary), run without arguments in the WASI model, writes exactly its input and returns normally, for every finite input and an explicit fuel bound. The Lean kernel and the independent checker Nanoda both accept [the whole proof](bench/evidence/campaign8-cat-whole-guest.json). That a real runtime behaves like the WASI model is tested, not proved. No other program has such a proof. |

The [release notes](CHANGELOG.md) keep apart what is proved, proved under conditions and only tested, and the
[evidence ledger](docs/EVIDENCE_0.3.md) names the theorem or run behind each claim and who checked it.
See the [Campaign 3 ledger](bench/CAMPAIGN3.md) for repeated measurements
and failures. For example, the WASI held-out replay reached 62/62 after
the original 58/62 shown below. The [Campaign 7 ledger](bench/CAMPAIGN7.md)
covers the soundness of validation, and the [Campaign 6 ledger](bench/CAMPAIGN6.md)
covers what was added since: vector instructions, validation,
and mutable tables. The [release checks](docs/RELEASE.md)
separate installation evidence from the whole-guest proof required for 0.3. The [Campaign 8 page](bench/CAMPAIGN8.md)
has the comparison of loops.

## Campaign 2 results

**24,034 of 24,047 benchmark items** passed all three checks. These are complete
lifting, certificate acceptance with only the standard axioms, and agreement
with the reference runtimes on the test cases. The ten generated large modules
contribute 18,945 exports. The remaining tracks account for **5,089 of 5,102**.

| Track | Dev | Held-out on first evaluation |
|---|---:|---:|
| Original corpus | 1,133 / 1,133 | 228 / 228 |
| Floating point | 1,049 / 1,049 | 266 / 266 |
| WASI preview 1 | 292 / 292 | 58 / 62 |
| Linked programs | 253 / 261 | 73 / 73 |
| Rust | 995 / 995 | 230 / 230 |
| Rust with WASI | 407 / 408 | 105 / 105 |
| Generated large modules | 15,586 / 15,586 | 3,359 / 3,359 |

Outside these benchmarks, the [large third-party set](bench/RESULTS.md#c-scale-and-large-modules)
has 13,537 of 13,548 functions certified, including every function of the
2.48 MB resvg binary. Of these, 12,311 of 12,322 are from the seven modules
first evaluated in this run. No runtime comparison is claimed for this set.

Items are exports or execution cases, depending on the track. Equivalence of
builds is a separate theorem. On the original corpus, the prover established
observational equivalence for 1,018 of 1,060 loop-free development pairs
(732 kernel only and 286 using `bv_decide`) and 126 of 141 on the first held-out
run. On the separate Rust track, the corresponding counts were 299 of 536
and 82 of 141. Some proofs require a data segment to remain in memory. See
[benchmark results](bench/RESULTS.md#campaign-2) for exact hypotheses, open
cases, the large-module scaling measurements and third-party results.

## Working from a checkout

The [C tutorial](docs/TUTORIAL.md) goes from one C file to theorems about
its compiled binary. Run `sh docs/tutorial/run.sh` to replay it.

```sh
(cd lean && lake build Wasm2Lean w2lrun w2lspec w2lwasi w2llink)
pip install -e .                             # optional: the `wasm2lean` command (= python3 -m wasm2lean)

wasm2lean check foo.wasm                     # lift, let the Lean kernel check every certificate
wasm2lean prove all --exports foo.wasm       # trap-freedom, frame, termination per export, as a table
wasm2lean equiv foo-O0.wasm foo-O2.wasm      # prove two builds equivalent, function by function
wasm2lean prove contract foo.wasm my-contract  # prove a contract that you wrote, see docs/CONTRACTS.md
wasm2lean lean MyTheorems.lean               # check your own theorems, report the axioms each uses
wasm2lean wasi-run prog.wasm -- arg1 arg2    # run a WASI preview 1 program on the model
wasm2lean link A=a.wasm B=b.wasm             # several modules as one certified program
wasm2lean --help                             # every command; exit status 0 holds, 1 does not, 2 usage
```

By default, `check` certifies the exact file. `--func NAME` limits the request to
that function and its callees. Add `--no-callees` to restrict it further.
`--report report.json` records the scope, skipped and partial functions, and
the audit. A partial or skipped function in scope makes the command fail.

Every push runs the fast subset in CI (`sh bench/ci.sh`, about 6 minutes with a warm build cache): library build,
official spec suite in both interpreters, trap-state regression, negative controls and
stress cases, the list of unsupported features, and the tutorial.

To run the main benchmarks, install the compilers listed in [the log](CAMPAIGN_LOG.md) first.

```sh
(cd tools && npm ci)                         # wabt, binaryen, assemblyscript (benchmark only)

python3 bench/build.py                       # compile the corpus (clang, zig, asc, wabt)
python3 bench/run.py eval --split dev        # lift + certify + audit + differential test
python3 bench/run.py eval --split heldout    # logged in bench/results/HELDOUT_TOUCHES.log
python3 bench/spec.py fetch && python3 bench/spec.py run   # official core test suite
python3 bench/controls.py                    # negative controls and stress cases
python3 bench/trap_store.py                  # stores after traps, on live instances, against Node and wasmtime

python3 -m wasm2lean wasi-run prog.wasm --calls -- arg1 arg2        # a WASI preview 1 program on the model
sh tools/fetch_wasi_tools.sh                 # wasi-sdk, wasmtime (WASI track only)
python3 bench/tracks/wasi/build.py
python3 bench/wasi.py eval --split dev       # WASI track: lift, certify, compare with Node and wasmtime
python3 bench/regress.py --list              # all regression steps and their individual commands
python3 bench/campaign_totals.py             # recompute the table from the recorded data
```

### WASI file and descriptor assumptions

[What the WASI host means here](docs/WASI_SEMANTICS.md) lists all 46 functions of
preview 1, what stays after a trap and after an exit, which theorems depend on which
model, and where Node and wasmtime disagree.

The Preview 1 model supports `fd_renumber` between two open slots. It uses
stable synthetic inode numbers for regular files within one run. A write
to an append descriptor goes to EOF, including a positional write. Growth
is limited to 16 MiB per file by default. An initially larger snapshot
can still be read or overwritten within its existing size. See the
[comparison with Node and Wasmtime](bench/evidence/campaign3-ood-wasi-files.json)
for remaining disagreements.

### WASI directory-size assumptions

With `wasi-run --dir DIR`, the runner copies files and records the host-reported
sizes of the initial directories, including the preopen. Both path and
descriptor stat see that snapshot value; regular file size still comes from
modeled contents. An abstract host without snapshot metadata uses zero, as do
newly created directories and directories whose membership changes. This does
not model a real filesystem's later allocation decisions. File times start at the start
of the clock, not at the times of the host's files. A reproducible concrete claim must record the initial
directory sizes rather than assuming they agree across filesystems.

## Install the wheel outside a checkout

From a source checkout, build a wheel with `python3 -m pip wheel --no-deps .`.
Install the wheel in a virtual environment and run `wasm2lean setup` with Lake
available through elan. This stages the exact Lean source bundled in the wheel
in a writable, content-keyed cache and compiles the library and runners. After
setup, the commands above work without a Wasm2Lean checkout. Set
`WASM2LEAN_LEAN_DIR` to a new path if you want to choose the project
location. Run `wasm2lean setup --check` for a JSON report of the Lean
version, project directory, source digest and installed runners. It
checks that the library is present and the four runners are executable.
Run `wasm2lean quickstart` to verify a proof.

| Symptom | Resolution |
|---|---|
| Active Lean version differs from the pin | Check `LEAN_BIN` and `ELAN_TOOLCHAIN` for overrides. Use elan on `PATH` and rerun setup. |
| Lake is unavailable | Install elan, ensure `lake` and `lean` are on `PATH`, and rerun `wasm2lean setup`. |
| The Lean library or a runner is missing | Run `wasm2lean setup` in the active virtual environment. The `--source-only` option skips compilation. |
| The project differs from the bundled sources | Keep local edits. Unset `WASM2LEAN_LEAN_DIR` to use the content-keyed cache or select a new path, then rerun setup. |

The default cache is under `$XDG_CACHE_HOME/wasm2lean`, or
`~/.cache/wasm2lean` when the variable is unset. The [release guide](docs/RELEASE.md)
explains how to rebuild and compare the wheel and source distribution.

## What a lifted module contains

For `unsigned gcd(unsigned a, unsigned b)` compiled by `clang -O2`:

```lean
def bytes  : List Nat := ...                         -- the file
def module : Module   := ...                         -- its AST, written by the lifter
theorem decode_eq : decode bytes = some module       -- kernel-checked

-- σ: the type of the host state, any.  host : Host σ, the imports.  w : World σ, the
-- host state and the trace of calls made to the host so far.
def f0 (host) (fuel) (mem) (w) (g0 g1 a0 a1 : BitVec 32) : FRes σ :=     -- function 0 is,
  invoke host fuel module 0 [.i32 a0, .i32 a1] ⟨mem, [.i32 g0, .i32 g1], w⟩  -- by definition, the semantics

theorem f0.eq_succ : f0 host (fuel + 1) mem w g0 g1 a0 a1 =
  f0.n0 host fuel mem w g0 g1 a0 a1 0#32
theorem f0.n2.eq_succ : f0.n2 host fuel (lf0 + 1) mem w g0 g1 l0 l1 l2 =     -- the loop
  bif I32.isZero l1 then .trap ⟨mem, [.i32 g0, .i32 g1], w⟩
  else bif I32.isZero (l0 % l1) then f0.n3 host fuel mem w g0 g1 l1 (l0 % l1) l1
       else f0.n2 host fuel lf0 mem w g0 g1 l1 (l0 % l1) l1
theorem f0.n3.eq : f0.n3 host fuel mem w g0 g1 l0 l1 l2 = .ok [.i32 l2] ⟨mem, [.i32 g0, .i32 g1], w⟩
```

No operand stack, no locals array. Join points are functions, loop headers are recursive
functions on a fuel counter, shared values are `let`-bound, memory accesses and calls are
binders (`optK (Mem.load32 mem ea) (fun x => ...) (.trap st)`, `callRetK ...`).

Traps and exits (`proc_exit`) carry the whole store at the point where execution
stopped: memory, globals, and the world (host state and trace of host calls). Writes
made before a trap remain visible to subsequent invocations, including writes made
inside a callee or by an imported function. `python3 bench/trap_store.py` checks this on
live instances (every trap is followed by a reader on the same instance) in both
interpreters and against Node and wasmtime. A trap is recoverable for the embedder, so
all of the store is observable after it. `proc_exit` ends a WASI command: an embedder
observes the exit code, the output, the files and the trace; the memory and the globals
at the exit are carried too and can be read by calling another export, which both
reference runtimes allow. What holds where:

| Guarantee | Successful return | Trap | Exit |
|---|---|---|---|
| Lifted equations (the outcome, with its store) | yes | yes | yes |
| Frame contract (what the function may have changed) | yes | yes, about the store of the trap | yes, about the store of the exit |
| Stack-free summary (`FRes.view`) | memory outside the dead frame, globals, world | world only | world only |

From these equations `lean/Showcase/Gcd.lean` proves

```lean
theorem gcd_correct (hfuel : b.toNat + 1 < fuel) :
  f0 host fuel mem w g0 g1 a b =
    .ok [.i32 (BitVec.ofNat 32 (Nat.gcd a.toNat b.toNat))] ⟨mem, [.i32 g0, .i32 g1], w⟩
```

that is: the compiled bytes compute the mathematical gcd, do not trap, call nothing
outside, and leave memory, globals and the world untouched, for every host.
`lean/Showcase/Arith.lean` proves bit-vector specifications and clang-versus-zig
equivalence for loop-free functions with `bv_decide` (those proofs add `bv_decide`'s own
checker axiom; the gcd proof and all lifting certificates do not).

## What is trusted and what is checked

The kernel checks `decode bytes = some module` and the equations at Wasm
program points. The functions on the left of those equations are defined by
invoking the reference interpreter. `kernel_rfl` supplies definitional
equalities, and large certificates also compose proved lemmas for byte ranges,
lookups and instruction segments. The `#w2l_audit` command checks the generated
namespace, including unused axioms. The allowed axioms for decoding and lifting
are `propext`, `Classical.choice` and `Quot.sound`.

The statement depends on these definitions and assumptions.

- [Semantics](lean/Wasm2Lean/Semantics.lean), [decoding](lean/Wasm2Lean/Decode.lean),
  [memory](lean/Wasm2Lean/Memory.lean), [numeric operations](lean/Wasm2Lean/Numeric.lean),
  [floating point](lean/Wasm2Lean/Float.lean) and [basic types](lean/Wasm2Lean/Basic.lean)
  specify Wasm here. NaN choices left open by Wasm are a host parameter. The
  direct interpreter is proved equal to the continuation-passing interpreter
  (`Wasm2Lean.invoke_eq`). The official suite and V8 comparisons test fidelity
  to Wasm. Equivalence to the official specification remains unproved.
- A linked-program theorem also uses [linking](lean/Wasm2Lean/Link.lean).
  Statements about a concrete WASI model ([34 functions](lean/Wasm2Lean/Wasi.lean),
  [all 46](lean/Wasm2Lean/WasiFull.lean)) use that model. A theorem over arbitrary hosts only makes its explicit host
  assumptions. Check the hypotheses on memory, globals, stack and fuel.
- Property proofs using `bv_decide` or `native_decide` rely on native
  evaluation. We report those separately. Admitted theorems do not count.
  The Python parser, lifter and benchmark harness do not add proof rules.
  Inspect theorem statements and input bytes when applying a result to a file.

For a second type check, run `python3 bench/nanoda.py Tut` after the tutorial
with `leanexport` and `nanoda_bin` on the path. This exports the compiled Lean
environment to [nanoda](https://github.com/ammkrn/nanoda_lib). It checks the
declarations independently against the same definitions. It accepted the
tutorial and three generated modules of 64 KB, 256 KB and
[1.28 MB](bench/results/c2-I-nanoda-1m/nanoda.json). It rejected both
[negative controls](bench/results/c2-C3-nanoda-controls/nanoda.json).
See [the independent checks](bench/RESULTS.md#independent-checking) for scope
and limitations.

## The host: imports, WASI, and what a program asks of it

Every imported function is a field of `host : Host σ`. A call hands the host the
arguments, the memory and the globals of the caller and the host's own state, and gets
all of them back; the semantics appends the call to the trace of the world. Theorems
come in three strengths:

- **for every host**: the lifting equations, and everything proved from them without
  assumptions on `host`;
- **for every host that satisfies the interface contract** (`Wasi.Contract m host`: a
  function of the standard leaves the globals and the size of the memory alone, and one
  that returns nothing through memory changes no byte, whether it returns, traps or
  exits): the frame contract of every function (`Wasi.Contract.hostOK`);
- **against the model** (`Wasi.host m nan strict`, or `WasiFull.host` for all 46
  functions): what a program prints, which files it leaves, its exit code. The two agree on
  programs of the 34 functions of the first when links, times and access modes are off
  (`WasiFull.invoke_base`).

Per exported function the lifter reports which imports it may call and which it never
calls. "Never calls" is a theorem: it is the import mask of the function's
kernel-checked frame contract, whose statement includes that every event the function
adds to the trace is a call of an import in the mask.

```
$ python3 -m wasm2lean wasi-run bench/build/wasi/c/c_wc__wasisdk-O2.wasm --calls --stdin in.txt -- a bb
      2       5      29
wasm2lean: exit 0 (status 0), 4 host calls, 0 given a pointer out of bounds
         2  wasi_snapshot_preview1.fd_read
         1  wasi_snapshot_preview1.fd_fdstat_get
         1  wasi_snapshot_preview1.fd_write
```

## Design notes

These are the decisions that made "aim for 100%" possible. Each one is a response to a
concrete kernel behaviour.

1. **Continuation-passing reference semantics, structurally recursive on syntax.**
   Running it on concrete code with a symbolic state unfolds definitionally into a
   tail-form program. This lets the kernel check local instruction equations
   by definitional equality.
2. **Typed state.** Locals, globals and stack slots are typed bit-vector variables. The
   only place typing would be lost is a call return, so `callRetK` re-types results and
   globals against the declared types (a no-op on valid modules).
3. **Sealed primitives.** Anything that inspects a symbolic value (`I32.isZero`,
   `Mem.load32`, table lookup, ...) is wrapped in `sealv`, a projection of an `opaque`
   constant with a proved equation `sealv a = a`. Without this the kernel tries to
   decide `x + 4294967295 = 0` by unary arithmetic and never returns.
4. **Kernel-lazy node functions.** Nodes are declared with reducibility hint `opaque`
   (`defnode`), and `kernel_rfl` unfolds the left-hand side once. The kernel then runs the
   semantics to the next stuck primitive and only afterwards opens the node calls on the
   right. With ordinary hints both sides run in lock-step out of phase and backtrack
   exponentially on repetitive code.
5. **`let`-bound sharing.** A value written to a local is named once, so summaries are
   in SSA form and stay DAGs (an unrolled Fibonacci loop is otherwise exponential).
6. **Interpreter shape.** The match on the instruction comes first and each alternative
   is a closed function, so one kernel step does not copy the interpreter.

## Benchmark

`bench/src`: 111 programs written for this benchmark, 440 modules.

| Family | Programs | Configurations |
|---|---|---|
| C | 61 | clang 18 `-O0`, `-O1`, `-O2`, `-Os -mbulk-memory`; `zig cc -O2`; binaryen `wasm-opt -O3` on the `-O0` build |
| Zig | 12 | `ReleaseSmall`, `ReleaseFast` |
| AssemblyScript | 12 | `asc -O0`, `-O3` |
| WAT (hand-written feature tests) | 26 | wabt |

The split is over programs, 20% of each family, chosen by a salted hash and frozen in
`bench/split.json` before the lifter was run on the corpus. All configurations of a
program stay on the same side. Development used the dev split and the fuzzer only. The
held-out split was run for the first time at commit `2f6f505` after dev reached 100%;
every held-out run is appended to `bench/results/HELDOUT_TOUCHES.log`.

## Limits

[docs/UNSUPPORTED.md](docs/UNSUPPORTED.md) is the complete list: every feature, WASI function and proof
command with a limit, what the tool answers when it meets one, and for most of them the test that shows it. The main ones:

- **Instructions.** i32/i64/f32/f64 with every numeric instruction and
  conversion, every fixed-width SIMD instruction, memory, control flow, calls, globals,
  `call_indirect`, `br_table`, multi-value, sign extension, saturating truncation,
  `memory.copy/fill/grow`. References are values. The instructions
  on tables and segments (`table.get/set/grow/size/fill/copy/init`, `elem.drop`, `memory.init`,
  `data.drop`) are lifted as calls to whoever manages the tables. The linking semantics is
  such a manager and runs them. For a host that leaves the table private they answer
  `.unsupported`, and no automatic property is claimed for a function that contains one.
  Relaxed SIMD, threads and tail calls
  are decoded but have no semantics: a function that can reach one gets an
  `.unsupported` leaf and is reported as partial. Shared and 64-bit memories, instructions on a second memory,
  exceptions, GC and typed function references are not decoded: the module is refused.
- **Fuel.** Summaries are fuel-indexed. The prover derives bounds for eligible
  functions without loops or recursion. A termination argument for a loop still requires a
  separate proof (see `gcd_correct`).
- **Host model.** Imports are an arbitrary `Host σ`, universally quantified in every
  lifting theorem. `Wasi.host`, which the command proofs name, covers 34 functions of WASI
  preview 1; a program that calls another one stops with `unsupported` there. `WasiFull.host`,
  which `wasi-run` uses, covers all 46. It has no real sockets and does not enforce rights
  beyond reading and writing. One preopened directory. See
  [docs/WASI_SEMANTICS.md](docs/WASI_SEMANTICS.md).
- **Custom sections.** The byte literal includes names and debug information
  by default. With `--strip-custom`, the certificate applies to the stripped file.
- **Size.** Modules over 32 KiB are split into Lean files by default. Giant
  equation batches can split again. Kernel checking remains mandatory at
  every size. Peak memory and time still depend on the program.
- **Indirect calls.** The lifted code keeps the table lookup symbolic.
  Automatic property proofs have additional table and target-count limits.
  Use `prove terminates --managed-table` only when the host provides the
  dispatch operation and you can establish that it never returns `.oof`.
  Check for the conditional verdict and review its hypotheses before use.
- **Rust.** The Rust tracks exercise `wasm32-unknown-unknown` and `wasm32-wasip1`.
  Unwinding, custom allocation failure handlers and WASI components remain open.

## Layout

```
lean/Wasm2Lean/    semantics, decoder, tactics (kernel_rfl, defnode, #w2l_audit), runner
lean/Showcase/     property proofs on lifted output
wasm2lean/         the lifter (wasmparse.py, lift.py)
bench/             corpus, build.py, run.py, fuzz.py, wild.py, harness.mjs, results/
```

## License

BSD 3-Clause. See [LICENSE](LICENSE).

## Contributing

We welcome contributions, including AI-assisted work. See [CONTRIBUTING.md](CONTRIBUTING.md) for project-specific starting points and review guidelines.
