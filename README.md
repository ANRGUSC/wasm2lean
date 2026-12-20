# wasm2lean

Lift an independently compiled WebAssembly module to Lean 4: a functional summary of
each function over typed bit-vectors, plus kernel-checked certificates that the summary
is the meaning of those exact bytes. In the spirit of RV2Lean, for Wasm.

```
module.wasm ──► wasm2lean (Python, untrusted) ──► Module.lean ──► Lean kernel
                                                    │
     bytes literal ── decode_eq ── module literal ──┤   every statement in the file
     node functions := reference semantics          │   is checked by the kernel;
     one tail-form equation per program point ──────┘   nothing is assumed
```

Property proofs (correctness, memory frames, cross-compiler equivalence) are a separate,
later step that uses the equations as rewrite rules. `lean/Showcase/` has examples.

## Results in one table

An *item* is one exported function. It passes when (1) it and everything it can call are
lifted completely, (2) the decode certificate and all their equations are accepted by the
kernel with no axioms beyond Lean's standard three, and (3) the reference semantics
agrees with V8 on 16 generated vectors (results, traps, final memory hash).

| Set | Modules | Items | All three | Equations | Wasm instrs |
|---|---|---|---|---|---|
| Dev 80% (90 programs) | 355 | 1133 | **1133 (100%)** | 6475 | 56,578 |
| Held-out 20% (21 programs), first touch | 85 | 228 | **228 (100%)** | 1438 | 14,631 |
| Fuzz (binaryen `--translate-to-fuzz`) | 300 | 761 | 761 (100%) | 10,283 | 52,887 |

On 27 third-party binaries from npm packages (427 functions, C and Rust), 274 functions
(64%) were certified at first touch and 423 (99.1%) after two fixes prompted by that
set. Details and every caveat about these numbers are in
[bench/RESULTS.md](bench/RESULTS.md).

## Quick start

New here? [docs/TUTORIAL.md](docs/TUTORIAL.md) goes from one C file to theorems about
its compiled binary in about ten minutes; `sh docs/tutorial/run.sh` replays it.

```sh
(cd lean && lake build)                      # library and runners; elan picks the Lean version
pip install -e .                             # optional: the `wasm2lean` command (= python3 -m wasm2lean)

wasm2lean check foo.wasm                     # lift, let the Lean kernel check every certificate
wasm2lean prove all --exports foo.wasm       # trap-freedom, frame, termination per export, as a table
wasm2lean equiv foo-O0.wasm foo-O2.wasm      # prove two builds equivalent, function by function
wasm2lean lean MyTheorems.lean               # check your own theorems, report the axioms each uses
wasm2lean wasi-run prog.wasm -- arg1 arg2    # run a WASI preview 1 program on the model
wasm2lean link A=a.wasm B=b.wasm             # several modules as one certified program
wasm2lean --help                             # every command; exit status 0 holds, 1 does not, 2 usage
```

Every push runs the fast subset in CI (`sh bench/ci.sh`, about 6 minutes with a warm build cache): library build,
official spec suite in both interpreters, trap-state regression, negative controls and
stress cases, and the tutorial.

The benchmark itself:

```sh
(cd tools && npm install)                    # wabt, binaryen, assemblyscript (benchmark only)

python3 bench/build.py                       # compile the corpus (clang, zig, asc, wabt)
python3 bench/run.py eval --split dev        # lift + certify + audit + differential test
python3 bench/run.py eval --split heldout    # logged in bench/results/HELDOUT_TOUCHES.log
python3 bench/spec.py fetch && python3 bench/spec.py run   # official core test suite
python3 bench/controls.py                    # negative controls and stress cases
python3 bench/trap_store.py                  # stores after traps, on live instances, against Node and wasmtime

python3 -m wasm2lean wasi-run prog.wasm --calls -- arg1 arg2        # a WASI preview 1 program on the model
sh tools/fetch_wasi_tools.sh                 # wasi-sdk, wasmtime (WASI track only)
python3 bench/wasi.py eval --split dev       # WASI track: lift, certify, compare with Node and wasmtime
python3 bench/regress.py --name myrun        # all of the above, with time and peak memory per step
```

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

Checked by the Lean kernel, per module:

- `decode bytes = some module`: the AST the equations talk about is what Lean's own
  decoder reads from the bytes.
- Every equation. Node functions are *defined* as the reference semantics run from a
  program point; each equation is closed by `kernel_rfl`, which hands `Eq.refl` straight
  to the kernel. The elaborator's unifier is never asked.
- `#w2l_audit`: the axioms of all theorems in the file. The benchmark requires
  `propext`, `Classical.choice`, `Quot.sound` only.

Checked a second time, by a type checker that shares no code with Lean's:
`bench/nanoda.py` exports the whole environment of a certificate (lean4export) and
hands it to [nanoda](https://github.com/ammkrn/nanoda_lib), a Lean 4 type checker
written in Rust, with only those three axioms permitted. It accepted the tutorial
module and two large-track modules (64 KB: 204,199 declarations; 256 KB: 247,230,
every certificate theorem among them), and refused both negative controls, a false
claim closed by `sorry` and one closed by `native_decide`
([results](bench/results/c2-C3-nanoda-large/nanoda.json)). With it, trusting a
certificate no longer means trusting the Lean kernel in particular.

Trusted:

- The Lean kernel.
- The definitions that say what Wasm means: `lean/Wasm2Lean/{Basic,Numeric,Float,Memory,Semantics,Decode}.lean`
  (about 2,120 lines; `Float.lean` is IEEE 754 arithmetic by exact result and rounding,
  with the NaN bits the specification leaves open chosen by an oracle that every theorem
  quantifies over). This is a new definitional interpreter, not the official spec and
  not yet connected to lean-wasm or Talos. It is tested against V8 on 50,736 vectors
  (floats compared bit for bit) with zero disagreements, and against the official core
  test suite: 27,177 commands pass, none fail, and every skipped command has a recorded
  reason ([per-file table](bench/results/c2-B-spec/SPEC_TABLE.md), `bench/spec.py`).
  Certificates are stated against the continuation-passing interpreter; the executables
  run a direct-style one that is proved equal to it (`Wasm2Lean.invoke_eq`).

- For theorems that name the WASI model, and only for those: `lean/Wasm2Lean/Wasi.lean`
  (32 functions of WASI preview 1 over an explicit state: descriptors, files,
  directories, arguments, environment, standard streams, a clock, a pseudo-random
  stream). It is tested against Node's `node:wasi` and wasmtime on the WASI track and on
  the official `wasi-testsuite`. A theorem stated for every host, or for every host that
  satisfies the interface contract (`Wasi.Contract`), does not depend on it.

Not trusted: the Python lifter and its parser. A bug there produces a rejected file.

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
- **against the model** (`Wasi.host m nan strict`): what a program prints, which files it
  leaves, its exit code.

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
   tail-form program. No per-program proof search, no induction, no `simp`: every
   certificate is a definitional equality.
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

- **Integers and floats, not SIMD.** i32/i64/f32/f64 with every numeric instruction and
  conversion, memory, control flow, calls, globals, `call_indirect`, `br_table`,
  multi-value, sign extension, saturating truncation, `memory.copy/fill/grow`. SIMD,
  threads, tail calls, reference-type table instructions and `memory.init`/`data.drop`
  are decoded but have no semantics: a function that can reach one gets an
  `.unsupported` leaf and is reported as partial. Exceptions and GC are not decoded.
- **Fuel.** Summaries are fuel-indexed. Termination and fuel-free statements are property
  proofs you write (see `gcd_correct`), not something the lifter produces.
- **Host model.** Imports are an arbitrary `Host σ`, universally quantified in every
  lifting theorem. The WASI preview 1 model covers 32 functions; `poll_oneoff`, the
  socket functions, symbolic and hard links, timestamps and rights have none, and a
  program that calls one stops with `unsupported` there. One preopened directory.
- **Custom sections** (names, debug info) are skipped by the decoder, so the
  certificate does not pin their bytes.
- **Size.** The decode certificate costs the kernel roughly 0.1 MB of memory per byte.
  Files over 32 KB are certified without their custom sections (stated in the file
  header); over 64 KB of remaining bytes the decode certificate falls back to
  `native_decide` and the audit reports the two compiler-trust axioms.
- **`call_indirect`** keeps the table lookup symbolic (`callIndirectFn`).
- **Rust** is not in the corpus: this machine had no `wasm32` target. Rust output appears
  only among the third-party binaries.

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
