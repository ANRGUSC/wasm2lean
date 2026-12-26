# Campaign 8: loops compared by checked simulation

Campaign 8 adds one mechanism for comparing two builds of a function with loops, recursion or
matched calls. It follows the [protocol](W3_PROTOCOL.md), whose pass marks were fixed before
the Lean checker existed, but after an untrusted Python prototype had run on the development rows
([what it had found](W3_PROTOCOL.md#changes)). **The round is not finished.** This page gives the state with the classes S2, S3
and S4 on the development rows. The held-out sets have not been run with it.

## What a proof says

For two decoded files and one exported function, the theorem `agree` says: take any host, any
arguments of the declared types, and any store that both builds share, with globals of the
declared types. If both invocations
finish, each within its own budget, their results are equal. That covers returned values or
a trap, the memory at that point, the globals and the world. In the protocol this is **class S2**.

**Class S3** compares a build that keeps locals in its stack frame with one that keeps them in
registers. The memory, at a return and at a trap, is compared outside the frame: the `K` bytes
below the stack pointer at entry, where the certificate names `K`. The returned values, the
memory size, the globals and the world must be equal. The theorem has three more premises:

- the stack pointer at entry is at least `K` and at most the memory size;
- `Apart`: no load, store, copy or fill of the second build, in this invocation, touches the
  frame. This is what "the program's own pointers do not point into those frames" means here. It is
  a premise about the run of the second build. No other theorem establishes it;
- at a trap, the stack pointer of the first build is not compared, because it may stop inside a call.

**Class S4** compares a debug build with a release build. It says: the debug build does not return,
or S2 or S3 holds. It is not an equivalence. When the debug build panics, it says nothing
about the release build. It is used only when one side is Rust's `-O0` build or Binaryen's version of it.

The counts of the three classes are kept apart everywhere. No row counts in two of them.

- It does not say that either build finishes, nor that one finishes when the other does.
- A module's functions that call an import are never matched. The checker claims nothing about them.
- `any` rows need no further assumption. Functions that reach `call_indirect` assume the module's
  own table (`host.indirect = none`), and the evidence marks them.
- `mixed` and `init` rows start from the initial values of the globals and assume that the memory
  has at least its declared size. The two modules may differ in constants of their global
  sections, so these theorems compare the shared mutable globals and give the template.
- The exact file bytes are tied to the modules by the existing decode theorems.

## How it works

1. [`Sim/Machine.lean`](../lean/Wasm2Lean/Sim/Machine.lean) runs the reference semantics one
   step at a time. `invoke_run`: every invocation that finishes is a run with the same result.
2. [`Sim/Term.lean`](../lean/Wasm2Lean/Sim/Term.lean) and
   [`Sim/Step.lean`](../lean/Wasm2Lean/Sim/Step.lean) run that machine on symbolic terms.
   `sstep_sound`: the machine does what the symbolic step says.
3. [`Sim/Check.lean`](../lean/Wasm2Lean/Sim/Check.lean) replays a certificate: pairs of loop
   headers, the relation between the two states at each, and a script that leads from each pair
   to the next. `Cert.finished`: an accepted certificate gives the statement above. The proof is
   one induction over the steps of the first build.
4. [`Sim/Frames.lean`](../lean/Wasm2Lean/Sim/Frames.lean) replays certificates of S3 and S4. The
   memory of the first build is split in two: the bytes of the frame, and the memory of the program.
   A load or store at a constant distance below the stack pointer works on the first part.
   Any other access of the first build must be one that the second build made before, at the same
   address, so the premise keeps it out of the frame. `FCert.finished` is the theorem.
5. [`Sim/NoReturn.lean`](../lean/Wasm2Lean/Sim/NoReturn.lean) decides, for S4, that a function never
   returns. A script may stop where the debug build calls one. `never_ok` is its theorem.
6. [`campaign8/search.py`](campaign8/search.py) looks for certificates. It is not trusted. It
   weakens the relation at a loop until one lap keeps it, chooses how many laps of one loop
   match one lap of the other, and splits small remainders into cases.
   [`campaign8/frames.py`](campaign8/frames.py) does this for S3 and S4 and finds the slots of the frame.

Lean's kernel evaluates the checker on each certificate. No proof uses native evaluation.
Each theorem depends only on `propext`, `Classical.choice` and `Quot.sound`.

## Development rows

| Rows | S2 | S3 | S4 | all three |
|---|---:|---:|---:|---:|
| Looping pairs | <!-- c8:dev:looping -->583 / 2,824 | <!-- c8:dev:looping:S3 -->252 / 2,824 | <!-- c8:dev:looping:S4 -->20 / 2,824 | <!-- c8:dev:looping:to S4 -->855 / 2,824 |
| Original corpus | <!-- c8:dev:looping:orig -->504 / 1,370 | <!-- c8:dev:looping:orig:S3 -->247 / 1,370 | <!-- c8:dev:looping:orig:S4 -->0 / 1,370 | <!-- c8:dev:looping:orig:to S4 -->751 / 1,370 |
| both builds optimised | <!-- c8:dev:looping:orig:optimised / optimised -->409 / 546 | <!-- c8:dev:looping:orig:optimised / optimised:S3 -->0 / 546 | <!-- c8:dev:looping:orig:optimised / optimised:S4 -->0 / 546 | <!-- c8:dev:looping:orig:optimised / optimised:to S4 -->409 / 546 |
| `-O0` against Binaryen's `-O3` of it | <!-- c8:dev:looping:orig:Binaryen(O0) / O0 -->81 / 90 | <!-- c8:dev:looping:orig:Binaryen(O0) / O0:S3 -->0 / 90 | <!-- c8:dev:looping:orig:Binaryen(O0) / O0:S4 -->0 / 90 | <!-- c8:dev:looping:orig:Binaryen(O0) / O0:to S4 -->81 / 90 |
| `-O0` against optimised | <!-- c8:dev:looping:orig:O0 / optimised -->14 / 374 | <!-- c8:dev:looping:orig:O0 / optimised:S3 -->126 / 374 | <!-- c8:dev:looping:orig:O0 / optimised:S4 -->0 / 374 | <!-- c8:dev:looping:orig:O0 / optimised:to S4 -->140 / 374 |
| Binaryen's build of `-O0` against optimised | <!-- c8:dev:looping:orig:Binaryen(O0) / optimised -->0 / 360 | <!-- c8:dev:looping:orig:Binaryen(O0) / optimised:S3 -->121 / 360 | <!-- c8:dev:looping:orig:Binaryen(O0) / optimised:S4 -->0 / 360 | <!-- c8:dev:looping:orig:Binaryen(O0) / optimised:to S4 -->121 / 360 |
| Rust | <!-- c8:dev:looping:rust -->79 / 1,454 | <!-- c8:dev:looping:rust:S3 -->5 / 1,454 | <!-- c8:dev:looping:rust:S4 -->20 / 1,454 | <!-- c8:dev:looping:rust:to S4 -->104 / 1,454 |
| both builds optimised | <!-- c8:dev:looping:rust:optimised / optimised -->49 / 414 | <!-- c8:dev:looping:rust:optimised / optimised:S3 -->5 / 414 | <!-- c8:dev:looping:rust:optimised / optimised:S4 -->0 / 414 | <!-- c8:dev:looping:rust:optimised / optimised:to S4 -->54 / 414 |
| `-O0` against Binaryen's `-O3` of it | <!-- c8:dev:looping:rust:Binaryen(O0) / O0 -->30 / 149 | <!-- c8:dev:looping:rust:Binaryen(O0) / O0:S3 -->0 / 149 | <!-- c8:dev:looping:rust:Binaryen(O0) / O0:S4 -->0 / 149 | <!-- c8:dev:looping:rust:Binaryen(O0) / O0:to S4 -->30 / 149 |
| `-O0` against optimised | <!-- c8:dev:looping:rust:O0 / optimised -->0 / 447 | <!-- c8:dev:looping:rust:O0 / optimised:S3 -->0 / 447 | <!-- c8:dev:looping:rust:O0 / optimised:S4 -->7 / 447 | <!-- c8:dev:looping:rust:O0 / optimised:to S4 -->7 / 447 |
| Binaryen's build of `-O0` against optimised | <!-- c8:dev:looping:rust:Binaryen(O0) / optimised -->0 / 444 | <!-- c8:dev:looping:rust:Binaryen(O0) / optimised:S3 -->0 / 444 | <!-- c8:dev:looping:rust:Binaryen(O0) / optimised:S4 -->13 / 444 | <!-- c8:dev:looping:rust:Binaryen(O0) / optimised:to S4 -->13 / 444 |
| Loop-free Rust pairs | <!-- c8:dev:loop-free -->212 / 536 | <!-- c8:dev:loop-free:S3 -->39 / 536 | <!-- c8:dev:loop-free:S4 -->42 / 536 | <!-- c8:dev:loop-free:to S4 -->293 / 536 |

Of the S2 rows, <!-- c8:dev:looping:no assumption -->527 / 2,824 looping and <!-- c8:dev:loop-free:no assumption -->208 / 536 loop-free
pairs need no assumption. Every S3 row needs `Apart`. An S4 row needs it when it has a frame.

Lean rejected none of the certificates that the search proposed. All rows were checked at commit
[`fde1fe5`](https://github.com/ANRGUSC/wasm2lean/commit/fde1fe5cafbd17733c759cbbd513b4f2ae5a6055) in [one run](https://github.com/ANRGUSC/wasm2lean/actions/runs/51897962118) of eight jobs.

The evidence is in [`evidence/campaign8-dev.json`](evidence/campaign8-dev.json): every proved row,
the assumption it needs, the hash of its Lean file, the commit and the run. The job log
of the run has one line for every row. [`campaign8/collect.py`](campaign8/collect.py) takes the
denominators from the frozen reports and recounts all numbers on this page in CI.

## Why the other rows are open

This is the most frequent obstacle that the search met for the weakest class it tried.

| Obstacle | Rows |
|---|---:|
| the second build has a frame | 996 |
| result | 354 |
| one side loops alone | 336 |
| recursive call without a partner | 151 |
| different globals | 123 |
| store through a pointer that the second build did not use | 54 |
| only the second build panics | 52 |
| call_indirect at an unknown index | 43 |
| memory | 38 |
| no case left | 35 |
| one side traps | 30 |

- *the second build has a frame*: both builds use the stack, most often for an array. S3 needs one
  build that does not. Most of these rows are Rust.
- *one side loops alone*, *result*, *memory*: the loops were changed in a way that the
  search does not follow, or the simplifier lacks a rule.
- *recursive call without a partner*: S3 has no matched calls yet, so recursive functions stay open.
- *different globals*: the initial values differ, or the globals at exit cannot be matched.
- *store through a pointer that the second build did not use*: the first build makes an access
  earlier than the second, or an access that the second does not make.
- *call_indirect at an unknown index*: formatting code of the Rust standard library.

Constant data lies at different addresses in different builds. A pair that reads such data has
no proof here, because the theorem allows any contents of the memory at entry.
An open row is not a difference between the builds.

## Pass marks so far

| Mark, development rows | Fixed before | Now |
|---|---:|---:|
| S1 or S2, looping pairs | 650 of 2,824 | <!-- c8:dev:looping -->583 / 2,824 |
| S1 to S3, looping pairs | 1,000 of 2,824 | <!-- c8:dev:looping:to S3 -->835 / 2,824 |
| S1 to S4, looping pairs | 1,250 of 2,824 | <!-- c8:dev:looping:to S4 -->855 / 2,824 |
| Loop-free Rust pairs without assumption | 200 of 536 | <!-- c8:dev:loop-free:no assumption -->208 / 536 |
| Loop-free Rust pairs, S2 or S3 | 330 of 536 | <!-- c8:dev:loop-free:to S3 -->251 / 536 |
| Rust no trap | 250 of 3,341 | not measured |

The mark for S2 was **missed by 67**. The mark for S3 was **missed by 165**. The mark for S4 was **missed by 395**. The mark for loop-free pairs without assumption was met, but it was no forecast:
the prototype had already accepted 205 of these rows when the mark was set at 200. The mark for loop-free pairs up to S3 was **missed by 79**.
Nothing was changed about the marks or the denominators. The old held-out split
and the new held-out set have not been run with this mechanism. These are development rows: the
rules of the simplifier were extended while looking at them.

## Negative controls

[`campaign8/regress.py`](campaign8/regress.py) runs in CI. Two builds of a small loop that
stores, sums and may trap must be proved, and so must a build with a stack frame (S3) and one
with a check that panics (S4). These must be refused:

- S2: another value stored, swapped operands, a dropped trap, another constant, another loop bound;
- S3: a frame address that escapes into the program's memory, a load through a pointer that the
  other build does not use, overlapping slots, a missing store, and the right certificate with a
  wrong slot map, a missing slot or a smaller frame;
- S4: the check without class S4, and a panic function that does return.

For every wrong build the search must find nothing, and Lean must reject the certificate of the
right build when it is put on the wrong one. For a wrong certificate Lean alone is asked.

## Repeat it

```sh
python3 bench/build.py && python3 bench/tracks/rust/build.py
(cd lean && lake build Wasm2Lean Wasm2Lean.Sim.Frames)
python3 -m bench.campaign8.sweep --cohort dev --sources orig --programs adler --keep /tmp/adler
python3 bench/campaign8/regress.py
python3 bench/campaign8/collect.py --check bench/evidence/campaign8-dev.json
```

The cohort in [`campaign8/request.json`](campaign8/request.json) names the rows of a CI sweep: `dev`,
`heldout` (the old held-out split) or `holdout8` (the new set, read from its pins). The last two
commands of the round, to be run once at a frozen commit, are therefore:

```sh
python3 -m bench.campaign8.sweep --cohort heldout --kinds looping,loop-free
python3 bench/holdout8/build.py --check && python3 -m bench.campaign8.sweep --cohort holdout8
```

The runner for `holdout8` was tested on two development programs with a pin file made for the test.
