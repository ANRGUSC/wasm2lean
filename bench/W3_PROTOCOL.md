# Campaign 8 protocol: loops and Rust properties

Written on 2026-12-25 before the prover of this campaign existed in Lean and before any of it
ran on held-out material. Later changes are listed at the end with their date and reason.

## Denominators

The cohorts are those of [`campaign3_frozen.json`](campaign3_frozen.json). They do not change.

| Rows | Development | Old held-out | Total |
|---|---:|---:|---:|
| Looping pairs, original corpus | 1,370 | 350 | 1,720 |
| Looping pairs, Rust | 1,454 | 319 | 1,773 |
| Loop-free pairs, Rust | 536 | 141 | 677 |
| Loop-free pairs, original corpus | 1,060 | 141 | 1,201 |
| Rust functions | 3,341 | 730 | 4,071 |

The old held-out split has been measured many times. It is reported as a repeated measurement.

The **new held-out set** is [`holdout8`](holdout8/build.py). Its rule is mechanical: musl's C files
from the pinned `ziglang==0.14.1` wheel in the order of their SHA-256, the first 60 that build
under the six C configurations and export a looping function, and 24 published Rust crates at
exact versions behind wrappers written before this protocol. Programs that do not build are
dropped by the rule. `holdout8/pins.json` holds the source and binary hashes and the exported
looping functions, and CI rebuilds and compares them. Nobody lifts, proves or reads these
binaries before the one final run at a frozen commit. The denominator is every pair of
builds times every export that loops in at least one build.

## Statement classes

All are theorems about `invoke` on the two decoded files, for every argument list of the right
types, every initial memory and world, and every host. Only `propext`, `Classical.choice` and
`Quot.sound` may appear. The classes are counted separately and never added silently.

| Class | Conclusion | Assumptions |
|---|---|---|
| S1 `shared` | Equal complete results at every common fuel (relocation) | none |
| S2 `finished` | If both invocations finish, at any two budgets, their complete results are equal: values, memory, mutable globals, world; traps included, with the store at the trap | none, or the named entry premise I |
| S3 `frame` | As S2, but the memory is compared outside the stack frames below the entry stack pointer | I, and that the program's own pointers do not point into those frames |
| S4 `checked` | As S2 or S3, unless the debug build traps | as S2 or S3 |

- Premise **I** (initial globals): the globals hold the initial values of their module and the memory has at
  least the declared size. It is stated in the theorem.
- Premise **P** (private table): for functions that reach `call_indirect`, the table is that of
  the module (`host.indirect = none`). It is stated in the theorem.
- S2 is insensitive to termination. It does not say that either build finishes, nor that one
  finishes when the other does. A fuel bound or co-termination is counted in its own column.
- S4 is not an equivalence. A debug build checks for overflow, a release build wraps.

## Why the rows are open

Development rows, from the recorded reports and a structural comparison of the rebuilt binaries
(145 of 145 Rust binaries have their historical hashes).

| Looping pairs | Rows | Cause | Mechanism |
|---|---:|---|---|
| Same code up to function indices | 170 | never attempted (30 older proofs overlap) | S1 |
| Both builds optimised | 804 | rotated, unrolled (four copies in LLVM 18 `-O2`), renumbered locals, inlined callees | S2 simulation |
| `-O0` and Binaryen's `-O3` of it | 239 | same stack-frame writes, other control flow; the stack pointer became a constant | S2, often with I |
| C: `-O0` code against optimised code | 720 | locals live in memory in one build | S3 |
| Rust: debug build against release | 891 | overflow checks and debug assertions; most are not equivalent | S4 |
| Total | 2,824 | | |

| Rust loop-free pairs open in the strict count | Rows |
|---|---:|
| Proved before, but with native evaluation or premises | 164 |
| A residual difference (mostly a debug check) | 128 |
| Proof attempt failed | 105 |
| Not attempted | 4 |

| Rust functions, no fuel exhaustion | Rows |
|---|---:|
| Open, all reach `call_indirect` with a cyclic over-approximated call graph | 562 |

| Rust functions, no trap | Rows |
|---|---:|
| Contain or reach no instruction that can trap | 256 |
| Read or write memory through a pointer they are given, or reach a panic | 3,085 |

A function that dereferences an argument does trap for some argument. An unconditional
no-trap theorem is false for it, so this column cannot approach its denominator.

## Mechanisms in order of expected yield

1. **A checked simulation.** Both functions run symbolically side by side between pairs of
   cut points (loop headers and matched calls). The relation at a cut point is a vector of terms
   over shared variables, plus facts. An untrusted search proposes the cut points, the relation,
   the unrolling ratio and the case splits. A checker written in Lean replays them, and one
   theorem says that an accepted certificate implies S2. The kernel evaluates the checker.
   An untrusted prototype already matches about 470 development rows, before S3 and S4.
2. **Relocation** of closed call graphs on all pairs: 170 rows, S1.
3. **Stack frames as registers** in the same checker: up to 720 more rows, S3. Expected: half.
4. **Debug traps**: the same checker, stopping where the debug build traps, S4.
5. The same checker on the loop-free Rust pairs: kernel only, no native evaluation.
6. No-trap theorems from the one-sided version of the checker.

## Pass marks for this round

| Mark | Development | Old held-out | New held-out |
|---|---:|---:|---:|
| S1 or S2, looping pairs | 650 of 2,824 | 20% of 669 | 15% |
| S1 to S3, looping pairs | 1,000 of 2,824 | 30% of 669 | 25% |
| S1 to S4, looping pairs | 1,250 of 2,824 | 35% of 669 | 30% |
| Loop-free Rust pairs, no assumption (S2) | 200 of 536 | report | none |
| Loop-free Rust pairs, S2 or S3 | 330 of 536 | report | none |
| Rust no trap, no assumption | 250 of 3,341 | report | none |

- Every accepted row is a theorem that Lean's kernel checked, with its axioms audited.
- Negative controls: a changed store, a swapped operand, a dropped trap, a changed constant
  and a changed loop bound must be refused. One accepted control fails the round.
- No fuel mark: the 694 open rows need a termination argument for the formatting code of the
  standard library, which this round does not attempt.
- Misses are reported as misses. Marks, denominators and the held-out rule stay as they are.

## Order of runs

Development first, as often as needed. Then the old held-out split. Then the new held-out set
**once**, at a commit named in `CAMPAIGN8.md` before the run.

## Changes

- Before the new held-out set was pinned, its build script passed a linker flag that zig does not
  support. The flag is now left out for zig. Sources, configurations and denominators did not change, and no
  prover had seen a binary of the set.
- 2026-12-26, disclosure asked for by the review of PR #24. The marks were written before the Lean
  checker existed, not before any search ran. Mechanism 1 above names what the untrusted Python prototype had
  accepted among the looping development rows (about 470). It had also finished the 536 loop-free Rust
  development rows, 27 seconds before this protocol was committed: 205 accepted, 196 of them without
  initial globals. The mark of 200 for those rows was therefore close to a known result. It stays as
  it is and is reported with this caveat. The held-out marks were not informed by any held-out run.
- 2026-12-26, S3 for two builds with a frame. The class did not change: the memory is compared outside the stack
  frames below the entry stack pointer. Its premise, that the program's own pointers do not point into those
  frames, is now stated for both builds (`Separate`), with the list of the instructions that use the frame.
  Two premises were added for these certificates. The memory has at most 4 GiB, which every valid 32-bit memory satisfies. If
  calls are matched, the stack has room for the frame at every call (`StackRoom`). `CAMPAIGN8.md` counts
  the rows that need them. Marks, denominators and held-out sets did not change.
