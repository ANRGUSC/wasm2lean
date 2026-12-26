# Frozen memory-loop comparisons: AssemblyScript fillInc and sum

The original development benchmark contains both comparisons under
`as/as_memory/asc-O0` and `as/as_memory/asc-O3`. The two modules are distinct
but the `fillInc` symbols lower to the same normalized loop. They have
different function indices (1 and 3). For `sum`, indices are 0 and 1; the
optimized binary swaps the two loop locals representing counter and sum.
We rebuild from the original
AssemblyScript source with the original compiler flags and check the exact
raw byte digests before lifting either relevant export.

`FillProof.fillInc_same_fuel` proves equality of the complete execution
result for every shared fuel, all 32-bit arguments, and all initial memories
and modeled worlds. It includes traps and the stores that happen before a
trap. It is deliberately not a statement about independent small fuel
budgets or a claim that every execution terminates. The script is a manual
first proof for a frozen benchmark pair, not automated invariant synthesis.

The `SumProof` and `SumSufficient` modules establish both claims for `sum`,
including matched traps on out-of-bounds reads. The two proofs reuse the
checked signed ranking lemma. They are two frozen development comparisons,
not held-out or push-button coverage.

```sh
(cd tools && npm ci)
(cd lean && lake build Wasm2Lean)
W2L_FILL_WORK=/absolute/path/to/evidence sh bench/loop-frozen/run.sh
python3 bench/nanoda.py FillSufficient SumSufficient --build-dir /absolute/path/to/evidence
```

Leave out the last line if the independent checker's executables are
unavailable. The Lean kernel and independent replay outcomes are reported
separately.

The same script also runs the new lockstep generator on both pairs. It searches
for a typed pairing of loop operands, then asks Lean to prove whole-result
equality by induction at common fuel. It rediscovers the counter/accumulator
swap for `sum` without a hand-supplied mapping. The script also keeps the earlier
independent-fuel regression proofs. A changed-store control is
separately lifted but must not produce a lockstep proof; it does not change any
frozen denominator.

### Automatic proof sweep

For the complete AssemblyScript portion of the original development cohort,
run the following command from the repository root after preparing the tools
above. It selects six programs and all 14 looping pair identities from the
pinned report. Leave out `--all-as-dev` to rerun just the original five
programs and 12 comparisons. Neither mode touches held-out inputs.

```sh
PYTHONPATH=. python3 bench/campaign3_as_ranked_sweep.py /absolute/path/to/evidence --all-as-dev --seconds 12
```

The [Campaign 4 kernel replay](../evidence/campaign4-as-replay.json) records
12 unconditional ranked proofs and two conditional ones. All 14 also have
unconditional shared-fuel proofs.

The original slice pins ten binary digests. Campaign 4 also pins both
reconstructed `as_crc` builds. The historical report records the pair
identities and compiler configurations, without executable digests. Lean
checks each proposed local mapping, including dropped temporaries and
single-block leaf calls eliminated by inlining. The generator ranks signed
increments, countdowns and direct recursion. Recursive call depth can
decrease by a remainder, a signed-guarded decrement, or a lexicographic
pair of unsigned words. The pair bound uses a radix of 2^32, so it remains
valid even when one argument is the arbitrary result of a nested call.
These sufficient bounds can be much larger than the actual depth.

Two nested-loop cases use separate inductions over the outer and inner
budgets. Each entry into the inner loop resets its budget, so the bounds
cover the maximum nesting cost. Write `N = max(0, signed32(n))`.

- For `insertionSort`, the optimized code reorders three locals and skips
  an intermediate node. The outer index increases up to the signed limit.
  The inner index starts one below it and can reach −1. The signed rank
  lemmas prove that neither update wraps. Both budgets can be chosen
  independently at or above `N + 2`.
- For `crc32`, the inner index runs from zero to eight. The proof uses
  `max(N, 8) + 2` and normalizes reordered bitwise expressions. The
  `adler` comparison also matches reordered locals across byte loads.

These statements compare the complete results of the two compiled exports.
They do not establish that a sorting or checksum algorithm satisfies its
source-level specification.

A successful ranked proof implies equality of the full results with
independent budgets above the bound and rules out fuel exhaustion.
Traps remain observable results. The inclusive guards of `sumTo` and
`fact` require the limit to be below signed maximum. The two checked
`FactBoundary` witnesses show that the O0 code exhausts every finite
budget at the excluded input. The sweep fails on loss of a previously
required proof or misclassification of either conditional case.

Each generated ranked statement is checked separately and again inside
`CaseBundle`. The JSON maps the bundle's theorem names to frozen identities
and reports the exact conditions. The [combined independent replay](#combined-independent-replay)
includes both boundary witnesses and all conditional statements. A bundle
covers only accepted rows in this development slice.

### Post-tested C array loops

The [C probe](../evidence/campaign4-c-array.json) rebuilds `c/array_sum` at `clang-O1` and `clang-Os-bulk`
with the benchmark flags and Lean 4.37.1's Linux Clang and LLD. It checks
the raw file hashes before lifting. Campaign 4 pins these two binaries.
The earlier development report establishes which four exports to compare
and does not preserve the original executable hashes.

```sh
PYTHONPATH=. python3 bench/campaign4_c_array.py /absolute/path/to/arrays
```

For `sum`, `sum_sq`, `max_elem` and `count_neg`, the generator pairs
live locals, proves that unused temporaries can be set to zero, and
normalizes complementary signed entry guards. The back edge tests the
decremented length after the load. The positive-length invariant rules
out underflow, even for the extra first read in `max_elem`. A failed
read can still produce a matched trap.

The statements quantify over all common input arguments, initial memories,
stack globals and worlds. They compare complete results at shared fuel and
at independent fuel values of at least `unsigned32(n) + 1`. The receipt
lists two theorem names for each pair, so eight theorem audits represent
four comparisons.

### Combined independent replay

CI imports `ArrayBundle` and `CaseBundle` into one root. The
[scoped Nanoda replay](../evidence/campaign4-loop-nanoda.json) included
all safe declarations in 35 namespaces plus their transitive dependencies.
The namespace counts total 1,045 theorem constants, including auxiliary
declarations generated by Lean. Nanoda checked 7,218 declarations with
zero typechecker errors. It reported one warning while printing axioms.
The kernel audits list only `propext`, `Classical.choice` and `Quot.sound`.

The full-environment attempt was stopped under memory pressure. This
scoped run excludes unrelated Lean tooling. The replay script fails on
a changed namespace count or a dependency on an unapproved axiom.

To reproduce the combined run on Linux,
choose a work directory on a disk with room for the exported environment.
Use the pinned Lean toolchain, the Node packages in `tools`, and put
`leanexport` and `nanoda_bin` on `PATH`.

```sh
set -eu
export LEAN_BIN="$(cd lean && lean --print-prefix)/bin"
work="$(mktemp -d "$PWD/loop-replay.XXXXXX")"
export TMPDIR="$work"
PYTHONPATH=. python3 bench/campaign3_as_ranked_sweep.py "$work" --all-as-dev --seconds 12
PYTHONPATH=. python3 bench/campaign4_c_array.py "$work"
cp bench/loop-frozen/LoopCampaign.lean "$work/"
export LEAN_PATH="$PWD/lean/.lake/build/lib/lean:$work"
(cd "$work" && "$LEAN_BIN/lean" -o LoopCampaign.olean LoopCampaign.lean)
sh bench/loop-frozen/replay.sh --threads 1 --build-dir "$work"
```

The two kernel reports are `sweep.json` and `array-sweep.json` in the
work directory. Nanoda writes its separate result under `bench/results/`.
An accepted replay preserves every assumption in the checked theorem.

### Direct-call relocation across compiler builds

Some compiler configurations leave a loop's instructions intact and move
its helpers to different indices. [Relocate.lean](Relocate.lean) proves
when that change preserves the complete result. The Python search proposes
a finite map of function indices. Lean checks every reachable direct call
against the map, including back edges in recursive graphs, and compares
the transformed code, signatures, locals, global types and result arities.
It rejects imported functions, indirect calls and type-indexed blocks.
These restrictions define the proof method's current scope.

For every accepted comparison the kernel checks both original file decodes,
the unique exported name and index on each side, and equality of invocations
at every common fuel value for the same host, arguments and initial store.
This includes matched traps and matched fuel exhaustion. A second theorem
allows independent budgets **if both invocations finish without exhausting
fuel**. The method does not derive a sufficient budget. The ranking proofs
above remain a separate category of evidence.

Rebuild the development comparisons on Linux using the same Lean and Rust
toolchains as CI. Rust 1.97.0 must include the wasm32-unknown-unknown target.

```sh
export LEAN_BIN="$(cd lean && lean --print-prefix)/bin"
export RUSTUP_TOOLCHAIN=1.97.0
PYTHONPATH=. python3 bench/campaign4_relocate.py /absolute/path/to/relocation
```

Add `--cohort rust-dev` or `--cohort original-dev` to limit the run.
The selected programs include known structural matches. The report includes
all looping exports for the selected build pairs, including open comparisons.
This is a focused development experiment. It does not estimate held-out
performance or change an earlier score.

### Campaign 4 coverage

The [Rust relocation report](../evidence/campaign4-relocations.json) records
all 20 looping comparisons across the seven selected builds of `n_ascii`,
`n_fixed` and `n_recur`. All seven file hashes match the historical Rust
build shards. The Lean kernel checked 11 shared-fuel proofs and rejected
each corresponding graph with its helpers removed. Nine comparisons
remain open. To reproduce this report, use `--cohort rust-dev`. The Clang
relocation experiment is separate and has no result counted here.

These 11 comparisons are disjoint from the 14 AssemblyScript pairs, four
C array pairs and the [earlier Rust `sum_even` comparison](../rust-frozen/README.md).
That gives 30 development identities with shared-fuel proofs in the 3,493-row
frozen inventory. Twelve AssemblyScript pairs, four C array pairs and
`sum_even` also have unconditional sufficient-fuel bounds. The two remaining
AssemblyScript bounds exclude signed maximum. The scoped Nanoda replay
above covers the AssemblyScript and C array bundles. No held-out score changed.

## Campaign 8 coverage

[Campaign 8](../CAMPAIGN8.md) runs one mechanism on all looping development pairs. It proves <!-- c8:dev:looping -->620 / 2,824
of them equal, <!-- c8:dev:looping:no assumption -->564 / 2,824 without any assumption. Another <!-- c8:dev:looping:S3 -->349 / 2,824
agree outside the stack frames, under a premise about which accesses touch them (class S3), and
<!-- c8:dev:looping:S4 -->44 / 2,824 agree unless the debug build does not return (class S4). The first statement differs from the ones above: *if both
invocations finish, their results, memory, globals and world are equal*. It gives no fuel bound
and does not say that either build finishes. These counts therefore do not add to the shared-fuel or
sufficient-fuel counts on this page.

| Looping pairs | Development | Old held-out split, repeated | New held-out set, first run |
|---|---:|---:|---:|
| S2 | <!-- c8:dev:looping -->620 / 2,824 (22.0%) | <!-- c8:heldout:looping -->159 / 669 (23.8%) | <!-- c8:holdout8:looping -->109 / 1,085 (10.0%) |
| S3 | <!-- c8:dev:looping:S3 -->349 / 2,824 (12.4%) | <!-- c8:heldout:looping:S3 -->85 / 669 (12.7%) | <!-- c8:holdout8:looping:S3 -->26 / 1,085 (2.4%) |
| S4 | <!-- c8:dev:looping:S4 -->44 / 2,824 (1.6%) | <!-- c8:heldout:looping:S4 -->28 / 669 (4.2%) | <!-- c8:holdout8:looping:S4 -->13 / 1,085 (1.2%) |
| S2 to S4 | <!-- c8:dev:looping:to S4 -->1,013 / 2,824 (35.9%) | <!-- c8:heldout:looping:to S4 -->272 / 669 (40.7%) | <!-- c8:holdout8:looping:to S4 -->148 / 1,085 (13.6%) |

The old split is a repeated measurement. The new set was run once, and had not been seen before. Earlier held-out scores do not change.
