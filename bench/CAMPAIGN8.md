# Campaign 8: loops compared by checked simulation

Campaign 8 adds one mechanism for comparing two builds of a function with loops, recursion or
matched calls. It follows the [protocol](W3_PROTOCOL.md), whose pass marks were fixed before
the Lean checker existed, but after an untrusted Python prototype had run on the development rows
([what it had found](W3_PROTOCOL.md#changes)). **The round is finished.** This page has the results of the classes S2, S3
and S4 on the [development rows](#development-rows) and on two [held-out sets](#held-out-rows), and the [marks](#pass-marks) that were met and missed.

## What a proof says

For two decoded files and one exported function, the theorem `agree` says: take any host, any
arguments of the declared types, and any store that both builds share, with globals of the
declared types. If both invocations
finish, each within its own budget, their results are equal. That covers returned values or
a trap, the memory at that point, the globals and the world. In the protocol this is **class S2**.

**Class S3** compares builds that keep locals in a stack frame with builds that keep them in
registers or in another frame. The memory, at a return and at a trap, is compared outside the frames: the `K` bytes
below the stack pointer at entry, where the certificate names `K`. The returned values, the
memory size, the globals and the world must be equal. Two kinds of certificates prove it.

*One frame* (`Sim/Frames.lean`). Only the first build has a frame. The theorem has these premises:

- the stack pointer at entry is at least `K` and at most the memory size;
- `Apart`: no load, store, copy or fill of the second build, in this invocation, touches the
  frame. This is what "the program's own pointers do not point into those frames" means here. It is
  a premise about the run of the second build. No other theorem establishes it.

*Two frames* (`Sim/Stack.lean`). Each build has its own slots, possibly none, and calls may be matched, so
recursive functions with frames are covered. The premises are:

- the stack pointer at entry is at least `K` and at most the memory size, and the memory has at most 4 GiB, as every
  valid 32-bit memory does;
- `Separate`, once for each build: in this invocation, only the listed instructions of the build touch
  the bytes of the frames. The theorem's text lists them. The checker refuses a certificate that uses a slot at an
  instruction that is not listed;
- `StackRoom`, only if calls are matched: when the invocation calls a function, the stack pointer is
  still at least `K` bytes above the lower end of the stack region that the theorem names. The memory is
  then compared outside that whole region.

These are premises about the runs of the two builds. No other theorem establishes them, and a program that uses the bytes
below its stack pointer in another way does not meet them. A theorem whose premises never hold says nothing. Two things guard
against that. The search refuses an address built from the stack pointer at an instruction that it would not list, so an array
that both builds keep in their frames and index with a variable stays open. And the sweep runs both builds on a few concrete
inputs ([`campaign8/premise.py`](campaign8/premise.py)). If runs finish and none of them meets the premises, the row does not count. This is
a test and no proof: [the table below](#development-rows) says for how many rows it found a run that meets them.

At a trap, the stack pointer is not compared, because it may stop inside a call.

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
5. [`Sim/Stack.lean`](../lean/Wasm2Lean/Sim/Stack.lean) replays the certificates with two frames and with
   matched calls. The memory of each build is one shared memory with the stack region of that build put in its place.
   `TCert.outside` and `TCert.finished` are the theorems. The induction is over the steps of the first build
   again, so a matched recursive call needs nothing else.
6. [`Sim/NoReturn.lean`](../lean/Wasm2Lean/Sim/NoReturn.lean) decides, for S4, that a function never
   returns. A script may stop where the debug build calls one. `never_ok` is its theorem.
7. [`campaign8/search.py`](campaign8/search.py) looks for certificates. It is not trusted. It
   weakens the relation at a loop until one lap keeps it, chooses how many laps of one loop
   match one lap of the other, and splits small remainders into cases.
   [`campaign8/frames.py`](campaign8/frames.py) does this for S3 and S4 and finds the slots of the frame,
   and [`campaign8/stack.py`](campaign8/stack.py) those of two frames. Every search starts afresh, so a
   certificate does not depend on the pairs before it. Each row has 45 seconds for all classes together. A search
   that does not stop is killed and its row is reported as `time`, so no row leaves the count.

Lean's kernel evaluates the checker on each certificate. No proof uses native evaluation.
Each theorem depends only on `propext`, `Classical.choice` and `Quot.sound`.

## Development rows

| Rows | S2 | S3 | S4 | all three |
|---|---:|---:|---:|---:|
| Looping pairs | <!-- c8:dev:looping -->620 / 2,824 | <!-- c8:dev:looping:S3 -->349 / 2,824 | <!-- c8:dev:looping:S4 -->44 / 2,824 | <!-- c8:dev:looping:to S4 -->1,013 / 2,824 |
| Original corpus | <!-- c8:dev:looping:orig -->531 / 1,370 | <!-- c8:dev:looping:orig:S3 -->336 / 1,370 | <!-- c8:dev:looping:orig:S4 -->0 / 1,370 | <!-- c8:dev:looping:orig:to S4 -->867 / 1,370 |
| both builds optimised | <!-- c8:dev:looping:orig:optimised / optimised -->434 / 546 | <!-- c8:dev:looping:orig:optimised / optimised:S3 -->4 / 546 | <!-- c8:dev:looping:orig:optimised / optimised:S4 -->0 / 546 | <!-- c8:dev:looping:orig:optimised / optimised:to S4 -->438 / 546 |
| `-O0` against Binaryen's `-O3` of it | <!-- c8:dev:looping:orig:Binaryen(O0) / O0 -->83 / 90 | <!-- c8:dev:looping:orig:Binaryen(O0) / O0:S3 -->2 / 90 | <!-- c8:dev:looping:orig:Binaryen(O0) / O0:S4 -->0 / 90 | <!-- c8:dev:looping:orig:Binaryen(O0) / O0:to S4 -->85 / 90 |
| `-O0` against optimised | <!-- c8:dev:looping:orig:O0 / optimised -->14 / 374 | <!-- c8:dev:looping:orig:O0 / optimised:S3 -->169 / 374 | <!-- c8:dev:looping:orig:O0 / optimised:S4 -->0 / 374 | <!-- c8:dev:looping:orig:O0 / optimised:to S4 -->183 / 374 |
| Binaryen's build of `-O0` against optimised | <!-- c8:dev:looping:orig:Binaryen(O0) / optimised -->0 / 360 | <!-- c8:dev:looping:orig:Binaryen(O0) / optimised:S3 -->161 / 360 | <!-- c8:dev:looping:orig:Binaryen(O0) / optimised:S4 -->0 / 360 | <!-- c8:dev:looping:orig:Binaryen(O0) / optimised:to S4 -->161 / 360 |
| Rust | <!-- c8:dev:looping:rust -->89 / 1,454 | <!-- c8:dev:looping:rust:S3 -->13 / 1,454 | <!-- c8:dev:looping:rust:S4 -->44 / 1,454 | <!-- c8:dev:looping:rust:to S4 -->146 / 1,454 |
| both builds optimised | <!-- c8:dev:looping:rust:optimised / optimised -->56 / 414 | <!-- c8:dev:looping:rust:optimised / optimised:S3 -->12 / 414 | <!-- c8:dev:looping:rust:optimised / optimised:S4 -->0 / 414 | <!-- c8:dev:looping:rust:optimised / optimised:to S4 -->68 / 414 |
| `-O0` against Binaryen's `-O3` of it | <!-- c8:dev:looping:rust:Binaryen(O0) / O0 -->33 / 149 | <!-- c8:dev:looping:rust:Binaryen(O0) / O0:S3 -->1 / 149 | <!-- c8:dev:looping:rust:Binaryen(O0) / O0:S4 -->5 / 149 | <!-- c8:dev:looping:rust:Binaryen(O0) / O0:to S4 -->39 / 149 |
| `-O0` against optimised | <!-- c8:dev:looping:rust:O0 / optimised -->0 / 447 | <!-- c8:dev:looping:rust:O0 / optimised:S3 -->0 / 447 | <!-- c8:dev:looping:rust:O0 / optimised:S4 -->19 / 447 | <!-- c8:dev:looping:rust:O0 / optimised:to S4 -->19 / 447 |
| Binaryen's build of `-O0` against optimised | <!-- c8:dev:looping:rust:Binaryen(O0) / optimised -->0 / 444 | <!-- c8:dev:looping:rust:Binaryen(O0) / optimised:S3 -->0 / 444 | <!-- c8:dev:looping:rust:Binaryen(O0) / optimised:S4 -->20 / 444 | <!-- c8:dev:looping:rust:Binaryen(O0) / optimised:to S4 -->20 / 444 |
| Loop-free Rust pairs | <!-- c8:dev:loop-free -->220 / 536 | <!-- c8:dev:loop-free:S3 -->61 / 536 | <!-- c8:dev:loop-free:S4 -->60 / 536 | <!-- c8:dev:loop-free:to S4 -->341 / 536 |

Of the S2 rows, <!-- c8:dev:looping:no assumption -->564 / 2,824 looping and <!-- c8:dev:loop-free:no assumption -->215 / 536 loop-free
pairs need no assumption. An S3 or S4 row with a frame needs `Apart` or `Separate`. Four S3 rows have no frame: for them
only the stack pointer at a trap is not compared.
Certificates of `Sim/Stack.lean` prove <!-- c8:dev:looping:stack -->60 / 2,824 looping and <!-- c8:dev:loop-free:stack -->29 / 536 loop-free pairs of S3 and S4;
<!-- c8:dev:looping:calls -->26 / 2,824 of the looping ones match calls and need `StackRoom`.

Of the proved rows, <!-- c8:dev:looping:premises -->376 / 2,824 looping and <!-- c8:dev:loop-free:premises -->109 / 536 loop-free ones have a premise about the
stack. For <!-- c8:dev:looping:premises met -->376 / 2,824 and <!-- c8:dev:loop-free:premises met -->109 / 536 of them a concrete run met every premise, and
for <!-- c8:dev:looping:premises met in a loop -->353 / 2,824 of the looping ones such a run went round a loop or into a call in both builds.
The test tries at most a second of small inputs for each row, and the evidence has the number of runs that finished and that met the premises.

Lean rejected 1 of the certificates that the search proposed. It is `is_sorted` of `rust/n_sort`, `-O0` against Binaryen's version of it: the search and
the checker disagree about one step. The row counts as open, and the file was accepted without it. One row that the sweep of `fde1fe5` had proved is lost:
`sort_unstable16` of `rust/n_sort`, `-O1` against `-Os-lto`. The search finds its certificate in 2 seconds on a free machine and ran out of its 3 seconds in CI. A file counts only if Lean accepts all of it and the axioms of every theorem are the three above. All rows were checked at commit
[`f93e9da`](https://github.com/ANRGUSC/wasm2lean/commit/f93e9da6ada56b9d5064212b30ca82d8e3f9571b) in [one run](https://github.com/ANRGUSC/wasm2lean/actions/runs/51944525407) of eight jobs.

The evidence is in [`evidence/campaign8-dev.json`](evidence/campaign8-dev.json): every proved row,
the assumption it needs, the hash of its Lean file, the SHA-256 of every module, the commit and the run. The job log
of the run has one line for every row. [`campaign8/collect.py`](campaign8/collect.py) takes the
denominators from the frozen reports and recounts all numbers on this page in CI.

## Held-out rows

Each held-out set was run once, from the merge commit
[`8ec386d`](https://github.com/ANRGUSC/wasm2lean/commit/8ec386d) of this mechanism. The branches of the two runs change
`campaign8/request.json` and nothing else. Nothing was changed after looking at a result, and no single held-out program was looked at.

- The **old held-out split** is a **repeated measurement**. Earlier campaigns have measured these programs many times, though never with this mechanism.
  [Run 51953870862](https://github.com/ANRGUSC/wasm2lean/actions/runs/51953870862).
- The **new held-out set** was seen **for the first time**. It has musl's C files and published Rust crates
  that a mechanical rule chose ([protocol](W3_PROTOCOL.md#denominators)).
  [Run 51953874301](https://github.com/ANRGUSC/wasm2lean/actions/runs/51953874301).

| Looping pairs | Development | Old held-out split | New held-out set |
|---|---:|---:|---:|
| S2 | <!-- c8:dev:looping -->620 / 2,824 (22.0%) | <!-- c8:heldout:looping -->159 / 669 (23.8%) | <!-- c8:holdout8:looping -->109 / 1,085 (10.0%) |
| S3 | <!-- c8:dev:looping:S3 -->349 / 2,824 (12.4%) | <!-- c8:heldout:looping:S3 -->85 / 669 (12.7%) | <!-- c8:holdout8:looping:S3 -->26 / 1,085 (2.4%) |
| S4 | <!-- c8:dev:looping:S4 -->44 / 2,824 (1.6%) | <!-- c8:heldout:looping:S4 -->28 / 669 (4.2%) | <!-- c8:holdout8:looping:S4 -->13 / 1,085 (1.2%) |
| **S2 to S4** | <!-- c8:dev:looping:to S4 -->1,013 / 2,824 (35.9%) | <!-- c8:heldout:looping:to S4 -->272 / 669 (40.7%) | <!-- c8:holdout8:looping:to S4 -->148 / 1,085 (13.6%) |

| By language | Development | Old held-out split | New held-out set |
|---|---:|---:|---:|
| C and other, S2 | <!-- c8:dev:looping:orig -->531 / 1,370 (38.8%) | <!-- c8:heldout:looping:orig -->132 / 350 (37.7%) | <!-- c8:holdout8:looping:orig -->92 / 705 (13.0%) |
| Rust, S2 | <!-- c8:dev:looping:rust -->89 / 1,454 (6.1%) | <!-- c8:heldout:looping:rust -->27 / 319 (8.5%) | <!-- c8:holdout8:looping:rust -->17 / 380 (4.5%) |
| C and other, S2 to S4 | <!-- c8:dev:looping:orig:to S4 -->867 / 1,370 (63.3%) | <!-- c8:heldout:looping:orig:to S4 -->202 / 350 (57.7%) | <!-- c8:holdout8:looping:orig:to S4 -->112 / 705 (15.9%) |
| Rust, S2 to S4 | <!-- c8:dev:looping:rust:to S4 -->146 / 1,454 (10.0%) | <!-- c8:heldout:looping:rust:to S4 -->70 / 319 (21.9%) | <!-- c8:holdout8:looping:rust:to S4 -->36 / 380 (9.5%) |

| S2 to S4, by builds | Development | Old held-out split | New held-out set |
|---|---:|---:|---:|
| C and other, both optimised | <!-- c8:dev:looping:orig:optimised / optimised:to S4 -->438 / 546 | <!-- c8:heldout:looping:orig:optimised / optimised:to S4 -->108 / 140 | <!-- c8:holdout8:looping:orig:optimised / optimised:to S4 -->81 / 282 |
| C and other, `-O0` / Binaryen's `-O3` of it | <!-- c8:dev:looping:orig:Binaryen(O0) / O0:to S4 -->85 / 90 | <!-- c8:heldout:looping:orig:Binaryen(O0) / O0:to S4 -->21 / 23 | <!-- c8:holdout8:looping:orig:Binaryen(O0) / O0:to S4 -->13 / 47 |
| C and other, `-O0` / optimised | <!-- c8:dev:looping:orig:O0 / optimised:to S4 -->183 / 374 | <!-- c8:heldout:looping:orig:O0 / optimised:to S4 -->38 / 95 | <!-- c8:holdout8:looping:orig:O0 / optimised:to S4 -->18 / 188 |
| C and other, Binaryen's build of `-O0` / optimised | <!-- c8:dev:looping:orig:Binaryen(O0) / optimised:to S4 -->161 / 360 | <!-- c8:heldout:looping:orig:Binaryen(O0) / optimised:to S4 -->35 / 92 | <!-- c8:holdout8:looping:orig:Binaryen(O0) / optimised:to S4 -->0 / 188 |
| Rust, both optimised | <!-- c8:dev:looping:rust:optimised / optimised:to S4 -->68 / 414 | <!-- c8:heldout:looping:rust:optimised / optimised:to S4 -->28 / 95 | <!-- c8:holdout8:looping:rust:optimised / optimised:to S4 -->23 / 114 |
| Rust, `-O0` / Binaryen's `-O3` of it | <!-- c8:dev:looping:rust:Binaryen(O0) / O0:to S4 -->39 / 149 | <!-- c8:heldout:looping:rust:Binaryen(O0) / O0:to S4 -->8 / 32 | <!-- c8:holdout8:looping:rust:Binaryen(O0) / O0:to S4 -->9 / 38 |
| Rust, `-O0` / optimised | <!-- c8:dev:looping:rust:O0 / optimised:to S4 -->19 / 447 | <!-- c8:heldout:looping:rust:O0 / optimised:to S4 -->17 / 96 | <!-- c8:holdout8:looping:rust:O0 / optimised:to S4 -->2 / 114 |
| Rust, Binaryen's build of `-O0` / optimised | <!-- c8:dev:looping:rust:Binaryen(O0) / optimised:to S4 -->20 / 444 | <!-- c8:heldout:looping:rust:Binaryen(O0) / optimised:to S4 -->17 / 96 | <!-- c8:holdout8:looping:rust:Binaryen(O0) / optimised:to S4 -->2 / 114 |

**What this shows.** On the new programs the mechanism proves less than half the share that it proves on the development rows. It was
built while looking at the development rows, and it fits them better than programs from elsewhere. The old split is close
to the development rows, or above them: it is a fifth of the same benchmark, chosen by a hash, and
earlier campaigns have measured it. So the first run on the new set is the better estimate for a program that nobody has tried.
*C and other* in the new set is C alone. The largest loss is there: Binaryen's build of `-O0` against an optimised build, where no pair of the new set was proved.

### Assumptions and premises

| Looping pairs | Development | Old held-out split | New held-out set |
|---|---:|---:|---:|
| S2 without any assumption | <!-- c8:dev:looping:no assumption -->564 / 2,824 | <!-- c8:heldout:looping:no assumption -->146 / 669 | <!-- c8:holdout8:looping:no assumption -->99 / 1,085 |
| certificates with two frames | <!-- c8:dev:looping:stack -->60 / 2,824 | <!-- c8:heldout:looping:stack -->4 / 669 | <!-- c8:holdout8:looping:stack -->13 / 1,085 |
| of these, with matched calls | <!-- c8:dev:looping:calls -->26 / 2,824 | <!-- c8:heldout:looping:calls -->0 / 669 | <!-- c8:holdout8:looping:calls -->2 / 1,085 |
| S3 or S4 with a premise about the stack | <!-- c8:dev:looping:premises -->376 / 2,824 | <!-- c8:heldout:looping:premises -->113 / 669 | <!-- c8:holdout8:looping:premises -->38 / 1,085 |
| of these, a concrete run met every premise | <!-- c8:dev:looping:premises met -->376 / 2,824 | <!-- c8:heldout:looping:premises met -->113 / 669 | <!-- c8:holdout8:looping:premises met -->38 / 1,085 |
| and it went round a loop or into a call | <!-- c8:dev:looping:premises met in a loop -->353 / 2,824 | <!-- c8:heldout:looping:premises met in a loop -->99 / 669 | <!-- c8:holdout8:looping:premises met in a loop -->35 / 1,085 |

A premise about the stack is an assumption about the runs of the two builds that no theorem establishes. The sweep tests it on small
concrete inputs, as for the development rows. In both sets some concrete run met every premise for every row that has one, so no row was
dropped for a premise that never holds. For the rows of the table that are missing in the last line, the runs that met the premises went round no loop and into no
call in at least one build. This is a test and no proof. One row of S3 or S4 in the new set has no premise about the stack, because its certificate has no frame.

### Loop-free Rust pairs

| Loop-free Rust pairs | Development | Old held-out split |
|---|---:|---:|
| S2 | <!-- c8:dev:loop-free -->220 / 536 (41.0%) | <!-- c8:heldout:loop-free -->44 / 141 (31.2%) |
| S3 | <!-- c8:dev:loop-free:S3 -->61 / 536 (11.4%) | <!-- c8:heldout:loop-free:S3 -->19 / 141 (13.5%) |
| S4 | <!-- c8:dev:loop-free:S4 -->60 / 536 (11.2%) | <!-- c8:heldout:loop-free:S4 -->12 / 141 (8.5%) |
| **S2 to S4** | <!-- c8:dev:loop-free:to S4 -->341 / 536 (63.6%) | <!-- c8:heldout:loop-free:to S4 -->75 / 141 (53.2%) |
| S2 without any assumption | <!-- c8:dev:loop-free:no assumption -->215 / 536 (40.1%) | <!-- c8:heldout:loop-free:no assumption -->43 / 141 (30.5%) |
| S2 or S3 | <!-- c8:dev:loop-free:to S3 -->281 / 536 (52.4%) | <!-- c8:heldout:loop-free:to S3 -->63 / 141 (44.7%) |

The new set has no loop-free rows. The protocol set no mark for the loop-free held-out rows.

### Open held-out rows

| Obstacle | Old split, looping and loop-free | New set |
|---|---:|---:|
| recursive call without a partner | 38 | 337 |
| result | 87 | 205 |
| one side loops alone | 76 | 95 |
| call_indirect at an unknown index | 55 | 42 |
| the program uses an address in the frame | 90 | 6 |
| different globals | 19 | 65 |
| memory | 33 | 46 |
| only the second build panics | 29 | 20 |
| one side traps | 22 | 24 |
| memory.copy | 0 | 34 |
| budget | 3 | 23 |
| time | 5 | 12 |
| memory.fill | 0 | 11 |
| table | 0 | 11 |
| memory.grow | 4 | 4 |
| one place addresses the frame and the program | 1 | 1 |
| certificate rejected by Lean | 1 | 1 |

Each row is counted once, with the obstacle that the search met for the weakest class it tried ([what the names mean](#why-the-other-development-rows-are-open)). *table* is
an instruction on tables that the search does not have. Lean rejected one proposed certificate in each set. Those rows
count as open, in the last line of the table. An open row is not a difference between the builds. No job failed, and nothing was run a second time.

The evidence is in [`evidence/campaign8-heldout.json`](evidence/campaign8-heldout.json) and
[`evidence/campaign8-holdout8.json`](evidence/campaign8-holdout8.json), in the format of the development rows. CI recounts both.

## Why the other development rows are open

This is the most frequent obstacle that the search met for the weakest class it tried.

| Obstacle | Rows |
|---|---:|
| result | 436 |
| one side loops alone | 291 |
| memory | 224 |
| recursive call without a partner | 224 |
| call_indirect at an unknown index | 176 |
| only the second build panics | 176 |
| one side traps | 107 |
| different globals | 101 |
| memory.grow | 76 |
| memory.copy | 57 |
| memory.fill | 42 |
| the program uses an address in the frame | 39 |
| time | 35 |
| budget | 20 |
| others | 1 |

- *one side loops alone*, *result*, *memory*: the loops were changed in a way that the
  search does not follow, or the simplifier lacks a rule.
- *recursive call without a partner*: one build calls itself where the other has a loop. The checker has no relation
  between a call and a lap.
- *memory.fill*, *memory.copy*: the certificates with two frames do not have these instructions yet.
- *different globals*: the initial values differ, or the globals at exit cannot be matched.
- *store through a pointer that the second build did not use*: the first build makes an access
  earlier than the second, or an access that the second does not make.
- *the program uses an address in the frame*: an array on the stack that is indexed with a variable, or passed to a function.
- *budget*, *time*: the search had 3 seconds for one way to describe the globals and the loops, and 45 for the row. In a sample of 28 such rows,
  four times as much time for each way, and 90 seconds for the row, found no certificate.
- *call_indirect at an unknown index*: formatting code of the Rust standard library.

Some open rows cannot be proved in these classes. LLVM changes the order of stores that may trap, for example in the
unrolled loop of `my_memset`. If one of them does trap, the two builds leave different bytes in memory, and
every class compares the memory at a trap.

**S1 adds no row.** A structural comparison found 170 looping development pairs that are the same code up to function
indices. All of them are proved in S2 already, so no relocation proofs were run for them.

Constant data lies at different addresses in different builds. A pair that reads such data has
no proof here, because the theorem allows any contents of the memory at entry.
An open row is not a difference between the builds.

## Pass marks

| Mark, development rows | Fixed before | Now |
|---|---:|---:|
| S1 or S2, looping pairs | 650 of 2,824 | <!-- c8:dev:looping -->620 / 2,824 |
| S1 to S3, looping pairs | 1,000 of 2,824 | <!-- c8:dev:looping:to S3 -->969 / 2,824 |
| S1 to S4, looping pairs | 1,250 of 2,824 | <!-- c8:dev:looping:to S4 -->1,013 / 2,824 |
| Loop-free Rust pairs without assumption | 200 of 536 | <!-- c8:dev:loop-free:no assumption -->215 / 536 |
| Loop-free Rust pairs, S2 or S3 | 330 of 536 | <!-- c8:dev:loop-free:to S3 -->281 / 536 |
| Rust no trap | 250 of 3,341 | not measured |

The mark for S2 was **missed by 30**. The mark for S3 was **missed by 31**. The mark for S4 was **missed by 237**. The mark for loop-free pairs without assumption was met. The mark for loop-free pairs up to S3 was **missed by 49**.
The prototype had already accepted 205 of the loop-free pairs when the mark of 200 was set, so meeting that mark was no forecast.
Nothing was changed about the marks or the denominators. These are development rows: the
rules of the simplifier were extended while looking at them.

### Held-out marks

The protocol fixed these before the Lean checker existed.

| Mark | Old split, fixed | Old split, result | New set, fixed | New set, result |
|---|---:|---:|---:|---:|
| S2, looping pairs | 20% of 669 | <!-- c8:heldout:looping -->159 / 669 (23.8%) **met** | 15% of 1,085 | <!-- c8:holdout8:looping -->109 / 1,085 (10.0%) **missed by 54** |
| up to S3 | 30% | <!-- c8:heldout:looping:to S3 -->244 / 669 (36.5%) **met** | 25% | <!-- c8:holdout8:looping:to S3 -->135 / 1,085 (12.4%) **missed by 137** |
| up to S4 | 35% | <!-- c8:heldout:looping:to S4 -->272 / 669 (40.7%) **met** | 30% | <!-- c8:holdout8:looping:to S4 -->148 / 1,085 (13.6%) **missed by 178** |

**All three marks for the new set were missed**, and none of them narrowly: the results are about two thirds, half and less than half of the marks.
All three marks for the old split were met. That split is a repeated measurement, so meeting its marks is weaker evidence than missing those of the new set.
The marks and the denominators stay as they were fixed.

## Negative controls

[`campaign8/regress.py`](campaign8/regress.py) runs in CI. Two builds of a small loop that
stores, sums and may trap must be proved, and so must a build with a stack frame (S3), one
with a check that panics (S4), two builds with different frames, and a recursive function with and without a frame. These must be refused:

- S2: another value stored, swapped operands, a dropped trap, another constant, another loop bound;
- S3: a frame address that escapes into the program's memory, a load through a pointer that the
  other build does not use, overlapping slots, a missing store, and the right certificate with a
  wrong slot map, a missing slot or a smaller frame;
- S4: the check without class S4, and a panic function that does return;
- two frames: an escaping address or a missing store in the second build, a wrong slot map for either build,
  frames that are too small, and a certificate that does not list the instructions that use a frame;
- premises that never hold: two builds that both keep an array in the frame and index it with a variable (only the
  search is asked, because the theorem itself would be true);
- matched calls: a recursive call with another argument or left out, a stack pointer that is not
  put back, and a matched call without its pair.

For every wrong build the search must find nothing, and Lean must reject the certificate of the
right build when it is put on the wrong one. For a wrong certificate Lean alone is asked.

## Repeat it

```sh
python3 bench/build.py && python3 bench/tracks/rust/build.py
(cd lean && lake build Wasm2Lean Wasm2Lean.Sim.Frames Wasm2Lean.Sim.Stack)
python3 -m bench.campaign8.sweep --cohort dev --sources orig --programs adler --keep /tmp/adler
python3 bench/campaign8/regress.py
python3 bench/campaign8/collect.py --check bench/evidence/campaign8-*.json
```

The cohort in [`campaign8/request.json`](campaign8/request.json) names the rows of a CI sweep: `dev`,
`heldout` (the old held-out split) or `holdout8` (the new set, read from its pins). The last two
commands of the round were run once, at the frozen commit `8ec386d`. That is the merge commit of pull request #29, as
this page had fixed before the runs. Running them again gives a repeated measurement.

```sh
python3 -m bench.campaign8.sweep --cohort heldout --kinds looping,loop-free
python3 bench/holdout8/build.py --check && python3 -m bench.campaign8.sweep --cohort holdout8
```

CI ran them, and runs them again, from a branch `w3/...` cut from the frozen commit that changes only `campaign8/request.json`, to
`{"cohort": "heldout", "kinds": "looping,loop-free"}` or `{"cohort": "holdout8", "kinds": "looping"}`.
`campaign8/collect.py --cohort heldout --logs ... --commit ... --run ... --out ...` turns the job logs into evidence.

The runner for `holdout8` was tested on two development programs with a pin file made for the test.
