# From a C file to a proved property

This walk-through compiles one C file to WebAssembly and proves properties of
the binary in Lean. CI runs `sh docs/tutorial/run.sh` on each push to check
the verdicts and selected hypotheses. File sizes, proof counts and timings
can vary with compiler and library versions.

For a first proof without a C compiler, try the [example bundled with the
wheel](../README.md#try-the-03-development-branch).

What you need: Python 3.9 or later, Lean 4 through `elan` (the version in
`lean/lean-toolchain`), and for this tutorial `clang` with the `wasm32` target and
`wasm-ld`. Build the library once:

```sh
cd lean && lake build && cd ..
pip install -e .          # optional: gives the `wasm2lean` command; `python3 -m wasm2lean` is the same
```

## 1. The C file

`docs/tutorial/tut.c` has six small functions. Two of them are the kind of code that is
easy to get subtly wrong:

```c
/* a + b, or the largest value when the sum does not fit */
uint32_t sat_add(uint32_t a, uint32_t b) {
    uint32_t s = a + b;
    return s < a ? UINT32_MAX : s;
}

/* the middle of [lo, hi], written so that it cannot overflow */
uint32_t midpoint(uint32_t lo, uint32_t hi) {
    return lo + (hi - lo) / 2;
}
```

The others are `safe_div` (division with both trapping cases handled), `plain_div`
(`a / b`), `gcd` (a loop) and `fill` (a loop that writes memory). Compile it:

```sh
clang --target=wasm32 -O1 -nostdlib -fno-builtin -Wl,--no-entry \
  -Wl,--export=sat_add -Wl,--export=midpoint -Wl,--export=safe_div \
  -Wl,--export=plain_div -Wl,--export=gcd -Wl,--export=fill \
  -o docs/tutorial/tut.wasm docs/tutorial/tut.c
```

From here on the C source plays no part. Everything is about the bytes of `tut.wasm`.

## 2. Lift and certify

```console
$ wasm2lean check docs/tutorial/tut.wasm
namespace Tut: 6 functions lifted (0 reach an instruction without semantics), 0 skipped, 29 equations
1 Lean files (43375 bytes) in …/lean/Generated
checked in 1.9 s (1.7 CPU-seconds, largest process 1763 MB)
decode certificate: accepted by the kernel
equations: 6 of 6 functions fully accepted
audit: 88 theorems; axioms of the equations: Classical.choice, Quot.sound, propext; of the decode certificate: Classical.choice, Quot.sound, propext
RESULT: certified
```

What that means, line by line:

- `lean/Generated/Tut.lean` now defines `Tut.module`, the module as a Lean value, and one
  Lean function per WebAssembly function: `Tut.f0` is `sat_add`, `Tut.f1` is `midpoint`,
  and so on in the order of the binary.
- *Decode certificate*: the kernel checked that decoding the exact bytes of `tut.wasm`
  with the trusted decoder gives `Tut.module`.
- *Equations*: for every function the kernel checked equations that say what the trusted
  interpreter does on it, for every host, memory, global and argument. For `midpoint`
  the whole function is one equation:

  ```lean
  theorem f1.n0.eq … : f1.n0 host fuel mem w g0 l0 l1 =
      .ok [.i32 ((I32.shrU (l1 - l0) 1#32) + l0)] ⟨mem, [.i32 g0], w⟩
  ```

  Read: it returns one value, `((hi - lo) >>> 1) + lo`, and leaves the memory, the
  global (the C stack pointer) and the host state as they were.
- *Audit*: every theorem of the file was traced to its axioms. Only Lean's three standard
  ones appear. The Python program that wrote the file is not trusted: had it written a
  wrong equation, the kernel would have rejected it and the result would be
  `NOT certified`.

This command checks the entire module. With `--func`, success covers only the
selected functions and their callees. Adding `--no-callees` narrows the check to
the selected functions themselves. Use `--report report.json` to save the scope
and the axiom audit.

## 3. One property of one function

```console
$ wasm2lean prove no-trap safe_div docs/tutorial/tut.wasm
function 2 `safe_div` of docs/tutorial/tut.wasm (loop-free)
PROVED  `safe_div` never traps.
  theorem Tut.f2.trapsx : FRes.isTrap (Tut.f2 host (fuel + 1) …) = false
  for every host, fuel, memory, globals and arguments
  axioms: Classical.choice, Quot.sound, propext (NOT kernel only: `bv_decide` was needed, 1 native-evaluation axiom)
```

Nobody wrote a specification. The tool derived from the equations a formula for "this
call traps", and showed the formula is `false`. Here that last step needed the
bit-vector decision procedure, and the output says so: a proof that used `bv_decide` is
never reported as kernel only.

When the property does not hold, the answer is the exact condition:

```console
$ wasm2lean prove no-trap plain_div docs/tutorial/tut.wasm
function 3 `plain_div` of docs/tutorial/tut.wasm (loop-free)
NOT PROVED  `plain_div` traps for some inputs. Exactly when (theorem Tut.f3.trapsx):
  FRes.isTrap (Tut.f3 host (fuel + 1) …) =
    I32.isZero a1 || I32.divSOvf a0 a1
  for every host, fuel, memory, globals and arguments
  axioms: Classical.choice, Quot.sound, propext (kernel only)
```

`a / b` traps exactly when `b` is zero or the quotient overflows (`INT32_MIN / -1`).
That is itself a theorem, and the exit status is 1 because what was asked for, "never
traps", is not true.

## 4. Everything, for every export

```console
$ wasm2lean prove all --exports docs/tutorial/tut.wasm
…
function                 no-trap                 terminates              frame
sat_add                  proved                  proved                  changes nothing
midpoint                 proved                  proved                  changes nothing
safe_div                 proved (bv_decide)      proved                  changes nothing
plain_div                traps for some inputs   proved                  changes nothing
gcd                      proved                  not attempted           changes nothing
fill                     not attempted           not attempted           writes
no-trap: proved for 4 of 6 functions
terminates: proved for 4 of 6 functions
```

The three properties:

- **no-trap**: the call does not trap. For `gcd`, which has a loop, the proof is by
  induction on the loop, with an invariant Lean computed from one iteration:

  ```console
  PROVED  `gcd` never traps (it has 1 loop: this says nothing about termination).
    theorem Tut.f4.never_traps.holds : FRes.isTrap (Tut.f4 host (fuel + 1) …) = false
    by induction on the loop fuel; the invariant is the trap test of one iteration, computed by Lean
    axioms: Classical.choice, Quot.sound, propext (kernel only)
  ```

- **terminates**: the call finishes within a stated amount of fuel (calls and loop
  iterations). Proved for functions without loops; for a loop it needs a measure and is
  not attempted.
- **frame**: what the call may change. `fill` may change bytes of the memory, cannot grow
  it, changes no global and calls no import; the others change nothing at all. The
  contract holds for the store a trap stops in as well as for the store of a return.

"Not attempted" is a different answer from "not proved": the tool says which cases it
does not try (here: a loop in a function that uses the memory) and never guesses.

## 5. Two builds of the same source

Compile the file again without optimisation:

```sh
clang --target=wasm32 -O0 -nostdlib -fno-builtin -Wl,--no-entry \
  -Wl,--export=sat_add -Wl,--export=midpoint -Wl,--export=safe_div \
  -Wl,--export=plain_div -Wl,--export=gcd -Wl,--export=fill \
  -o docs/tutorial/tut-O0.wasm docs/tutorial/tut.c
```

Do the two binaries behave the same?

```console
$ wasm2lean equiv docs/tutorial/tut-O0.wasm docs/tutorial/tut.wasm
docs/tutorial/tut-O0.wasm  against  docs/tutorial/tut.wasm
  fill
    Observations: NOT ATTEMPTED (first build: loop)
    Whole state: NOT ATTEMPTED (first build: loop)
  gcd
    Observations: NOT ATTEMPTED (first build: loop)
    Whole state: NOT ATTEMPTED (first build: loop)
  midpoint
    Observations: PROVED; axioms: Classical.choice, Quot.sound, propext (kernel only)
      Required hypotheses: hsp, hmem
      Initially equal stack pointers (first, second): [(0, 0)]
    Whole state: PROVED; axioms: Classical.choice, Quot.sound, propext (kernel only)
      Required hypotheses: hsp, hmem
      Initially equal globals (first, second): [(0, 0)]
  plain_div
    Observations: PROVED; axioms: Classical.choice, Quot.sound, propext (kernel only)
      Required hypotheses: hsp, hmem
      Initially equal stack pointers (first, second): [(0, 0)]
    Whole state: PROVED; axioms: Classical.choice, Quot.sound, propext (kernel only)
      Required hypotheses: hsp, hmem
      Initially equal globals (first, second): [(0, 0)]
  safe_div
    Observations: PROVED; axioms: Classical.choice, Quot.sound, propext (kernel only)
      Required hypotheses: hsp, hmem
      Initially equal stack pointers (first, second): [(0, 0)]
    Whole state: PROVED; axioms: Classical.choice, Quot.sound, propext (kernel only)
      Required hypotheses: hsp, hmem
      Initially equal globals (first, second): [(0, 0)]
  sat_add
    Observations: PROVED; axioms: Classical.choice, Quot.sound, propext (kernel only)
      Required hypotheses: hsp, hmem
      Initially equal stack pointers (first, second): [(0, 0)]
    Whole state: PROVED; axioms: Classical.choice, Quot.sound, propext (kernel only)
      Required hypotheses: hsp, hmem
      Initially equal globals (first, second): [(0, 0)]
6 exported functions in common
Observations: 4 of 6 proved, 0 not proved, 2 not attempted
Whole state: 4 of 6 proved, 0 not proved, 2 not attempted
Loop-free observations: 4 of 4 proved
statement: for the same arguments, memory, host state, stack pointer and values of the globals that
  correspond (the stack pointer, globals exported under one name, the others in order), the two functions
  give the same results, trap or exit code, and host trace (`FRes.obs`); "on the whole state"
  (`FRes.state`): also the same memory outside the stack frames and the same values of the globals that
  correspond, after a return, a trap or an exit; on a trap or an exit the stack pointer is left out when a
  build may set it (a build with a stack frame stops with it allocated)
```

The unoptimised build keeps its variables in a stack frame in memory; the optimised one
does not touch memory at all. The two hypotheses say the stack pointer leaves room for
that frame (`hsp`) and lies inside the memory (`hmem`); under them the two builds return
the same values and trap on the same inputs. For each export, the CLI lists the hypotheses of each proof independently.
The whole-state theorem also covers memory outside the stack frame and the
corresponding globals. The theorem leaves the contents of the stack frame unconstrained and allows
the stack pointer exception on a trap or exit described above.

The exit status reflects the observational proofs. Here it is 1 because `gcd` and `fill` still have open
goals. To check just two exports in a script, select them explicitly and
write their files to a separate directory so step 6 keeps all its summaries.
This command exits with status 0.

```sh
wasm2lean equiv docs/tutorial/tut-O0.wasm docs/tutorial/tut.wasm \
  --func safe_div --func midpoint -d "$(mktemp -d)"
```

## 6. Theorems of your own

The summaries of step 4 are ordinary Lean theorems in `lean/Generated/Tut/Prove.lean`.
`Tut.f0.sx` says what `sat_add` computes:

```lean
f0 host (fuel + 1) mem w g0 a0 a1 =
  .ok [.i32 (bif I32.isZero (I32.ofBool ((a0 + a1).ult a0)) then a0 + a1 else 4294967295#32)]
      ⟨mem, [.i32 g0], w⟩
```

That is the compiled code, not yet what the comment in the C file promises. The promise
is a statement about numbers, and `docs/tutorial/Properties.lean` proves it:

```lean
/-- `sat_add` is addition on the natural numbers, cut off at the largest 32-bit value. -/
theorem sat_add_spec {σ : Type} (host : Host σ) (fuel : Nat) (mem : Mem) (w : World σ)
    (g0 a b : BitVec 32) :
    ∃ r, f0 host (fuel + 1) mem w g0 a b = .ok [.i32 r] ⟨mem, [.i32 g0], w⟩ ∧
      r.toNat = min (a.toNat + b.toNat) (2 ^ 32 - 1) := by
  refine ⟨_, f0.sx host fuel mem w g0 a b, ?_⟩
  simp only [I32.isZero_eq, I32.ofBool]
  cases h : (a + b).ult a <;> simp [BitVec.ult, BitVec.toNat_add] at h ⊢ <;> omega

/-- `midpoint lo hi` lies between its arguments whenever `lo ≤ hi` (unsigned). -/
theorem midpoint_between … (h : lo ≤ hi) :
    ∃ m, f1 host (fuel + 1) mem w g0 lo hi = .ok [.i32 m] ⟨mem, [.i32 g0], w⟩ ∧ lo ≤ m ∧ m ≤ hi
```

Check the file and see what each theorem rests on:

```console
$ wasm2lean lean docs/tutorial/Properties.lean
Tut.sat_add_spec: proved, kernel only (axioms: propext, Classical.choice, Quot.sound)
Tut.midpoint_between: proved, kernel only (axioms: propext, Classical.choice, Quot.sound)
Tut.midpoint_between': proved, NOT kernel only (2 native-evaluation axioms of `bv_decide` or `native_decide`)
```

`midpoint_between'` is the same statement proved with `bv_decide` in one line. It is
shorter, and it is no longer decided by the kernel alone; the report keeps the two apart.

What these theorems say, in full: for the bytes of `tut.wasm`, under the WebAssembly
semantics in `lean/Wasm2Lean/Semantics.lean`, for every host the module could be linked
against, every memory contents and every value of its global, `sat_add` returns the
saturated sum and `midpoint` returns a value between its arguments when `lo ≤ hi`
under unsigned comparison. Neither changes the store. The two kernel proofs
rely on that semantics, the decoder and the Lean kernel. The
compiler is not: these are facts about its output.

## Where to go next

- A property of a loop that the tool does not attempt (termination of `gcd`, the bytes
  `fill` writes) is proved from the loop equations `Tut.f4.n*.eq_succ` by an induction
  of your own; `lean/Wasm2Lean/MemLemmas.lean` has the lemmas about loads and stores.
- A WASI program: `wasm2lean wasi-run prog.wasm -- ARGS` runs it on the model (build the runner once with
  `cd lean && lake build w2lwasi`), and its
  theorems are stated against `lean/Wasm2Lean/Wasi.lean`.
- Several modules: `wasm2lean link NAME=a.wasm NAME=b.wasm` lifts each once and checks
  the link certificate.
- [What has no semantics](UNSUPPORTED.md), and what the tool answers then.
- `wasm2lean --help` lists the commands. The proof commands return 0 when the
  requested goals hold, 1 for incomplete proofs and 2 for argument parsing
  errors. `wasi-run` returns the program's status.
