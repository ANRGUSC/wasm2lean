# Campaign 8: loops compared by checked simulation

Campaign 8 adds one mechanism for comparing two builds of a function with loops, recursion or
matched calls. It follows the [protocol](W3_PROTOCOL.md), whose pass marks were fixed before
any of it ran. **The round is not finished.** This page gives the state after the first
mechanism. The new held-out set has not been run.

## What a proof says

For two decoded files and one exported function, the theorem `agree` says: take any host, any
arguments of the declared types, and any store that both builds share, with globals of the
declared types. If both invocations
finish, each within its own budget, their results are equal. That covers returned values or
a trap, the memory at that point, the globals and the world. In the protocol this is class S2.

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
4. [`campaign8/search.py`](campaign8/search.py) looks for certificates. It is not trusted. It
   weakens the relation at a loop until one lap keeps it, chooses how many laps of one loop
   match one lap of the other, and splits small remainders into cases.

Lean's kernel evaluates the checker on each certificate. No proof uses native evaluation.
Each theorem depends only on `propext`, `Classical.choice` and `Quot.sound`.

## Development rows

| Rows | Proved |
|---|---:|
| Looping pairs | <!-- c8:dev:looping -->553 / 2,824 |
| of these without any assumption | <!-- c8:dev:looping:no assumption -->501 / 2,824 |
| Original corpus | <!-- c8:dev:looping:orig -->480 / 1,370 |
| both builds optimised | <!-- c8:dev:looping:orig:optimised / optimised -->389 / 546 |
| `-O0` against Binaryen's `-O3` of it | <!-- c8:dev:looping:orig:Binaryen(O0) / O0 -->77 / 90 |
| `-O0` against optimised | <!-- c8:dev:looping:orig:O0 / optimised -->14 / 374 |
| Binaryen's build of `-O0` against optimised | <!-- c8:dev:looping:orig:Binaryen(O0) / optimised -->0 / 360 |
| Rust | <!-- c8:dev:looping:rust -->73 / 1,454 |
| both builds optimised | <!-- c8:dev:looping:rust:optimised / optimised -->44 / 414 |
| `-O0` against Binaryen's `-O3` of it | <!-- c8:dev:looping:rust:Binaryen(O0) / O0 -->29 / 149 |
| `-O0` against optimised | <!-- c8:dev:looping:rust:O0 / optimised -->0 / 447 |
| Binaryen's build of `-O0` against optimised | <!-- c8:dev:looping:rust:Binaryen(O0) / optimised -->0 / 444 |
| Loop-free Rust pairs | <!-- c8:dev:loop-free -->210 / 536 |
| of these without any assumption | <!-- c8:dev:loop-free:no assumption -->206 / 536 |

Lean rejected none of the certificates that the search proposed. All rows were checked at commit
[`2f2ae99`](https://github.com/ANRGUSC/wasm2lean/commit/2f2ae9934d6a38b02268c58b775317264a01abad) in [one run](https://github.com/ANRGUSC/wasm2lean/actions/runs/51875559805) of eight jobs.

The evidence is in [`evidence/campaign8-dev.json`](evidence/campaign8-dev.json): every proved row,
the assumption it needs, the hash of its Lean file, the commit and the run. The job log
of the run has one line for every row. [`campaign8/collect.py`](campaign8/collect.py) takes the
denominators from the frozen reports and recounts all numbers on this page in CI.

## Why the other rows are open

| First obstacle met by the search | Rows |
|---|---:|
| memory | 881 |
| one side loops alone | 394 |
| result | 363 |
| one side traps | 344 |
| call_indirect at an unknown index | 284 |
| different globals | 223 |
| recursive call without a partner | 105 |
| globals | 3 |

- *memory*: the two builds leave different bytes in dead stack slots, or call panic code with
  different addresses. The first needs the frame statement S3 of the protocol. The second
  needs a statement that ignores the memory after a trap.
- *different globals*: Binaryen turned the stack pointer into a constant and the other build
  has another memory layout. This also needs S3.
- *one side loops alone*, *result*, *one side traps*: the loops were changed in a way that the
  search does not follow, or the simplifier lacks a rule, or a debug build checks for overflow.
- *call_indirect at an unknown index*: formatting code of the Rust standard library.

An open row is not a difference between the builds.

## Pass marks so far

| Mark, development rows | Fixed before | Now |
|---|---:|---:|
| S1 or S2, looping pairs | 650 of 2,824 | <!-- c8:dev:looping -->553 / 2,824 |
| S1 to S3, looping pairs | 1,000 of 2,824 | S3 not built |
| S1 to S4, looping pairs | 1,250 of 2,824 | S4 not built |
| Loop-free Rust pairs without assumption | 200 of 536 | <!-- c8:dev:loop-free:no assumption -->206 / 536 |
| Loop-free Rust pairs, S2 or S3 | 330 of 536 | <!-- c8:dev:loop-free -->210 / 536 |
| Rust no trap | 250 of 3,341 | not measured |

**The mark for looping pairs was missed by 97.** The mark for loop-free Rust pairs without
assumption was met. The other marks need S3 or S4, which are not built. The old held-out split
and the new held-out set have not been run with this mechanism. These are development rows: the
rules of the simplifier were extended while looking at them.

## Negative controls

[`campaign8/regress.py`](campaign8/regress.py) runs in CI. Two builds of a small loop that
stores, sums and may trap must be proved. Five wrong builds must be refused: another
value stored, swapped operands, a dropped trap, another constant and another loop bound. The
search must find nothing for them, and Lean must reject the certificate of the right build
when it is put on a wrong one.

## Repeat it

```sh
python3 bench/build.py && python3 bench/tracks/rust/build.py
(cd lean && lake build Wasm2Lean Wasm2Lean.Sim.Check)
python3 -m bench.campaign8.sweep --cohort dev --sources orig --programs adler --keep /tmp/adler
python3 bench/campaign8/regress.py
python3 bench/campaign8/collect.py --check bench/evidence/campaign8-*.json
```
