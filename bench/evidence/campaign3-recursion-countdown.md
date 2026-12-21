# Focused AssemblyScript loop checks

The generator in `bench/campaign3_lockstep.py` and the rank libraries under
`bench/loop-frozen/` were developed against Campaign 3 base `fa18c3d`. The
integrated implementation checkpoint is [`8db4d86`](https://github.com/ANRGUSC/wasm2lean/commit/8db4d86125e7f97d0d5a96462378ef23fb6d1bb9). These local checks were made during
development, before the integrated hosted replay.

Lean 4.37.1 accepted the ten exact [pinned modules](campaign3-as-ranked-sweep.json)
for the existing development slice. Their full lifts cover 34 functions,
195 equations and 658 audited theorems. Each raw module digest matched its
certified bytes. The seven newly checked comparisons below use identical
initial memories, globals and worlds on both sides. The statements compare
the entire result, including any trap state, and exclude exhaustion above
the indicated bound on **each** budget.

| Export | O0 / O3 indexes | Sufficient fuel | Additional premise |
|---|---|---|---|
| accumulate | 2 / 3 | max(0, signed n) + 2 | none |
| countDown | 3 / 3 | unsigned n + 2 | none |
| fib | 2 / 1 | unsigned n + 2 | none |
| sumTo | 0 / 0 | max(0, signed n) + 2 | signed n < 2147483647 |
| fibRec | 0 / 1 | unsigned n + 1 | none |
| gcd | 1 / 2 | unsigned b + 1 | none |
| ack | 2 / 0 | unsigned m × 2^32 + unsigned n + 1 | none |

Each statement audited to `Classical.choice`, `Quot.sound` and `propext`.
The recursive proofs use generated positional mappings. The `fib` check
used the explicit local injection [0, 2, 1, 3], and `sumTo` used [0, 2, 1].
The live sweep separately rediscovered `accumulate`, `countDown` and the
existing conditional `fact` case. Both signed-maximum divergence witnesses
in `FactBoundary.lean` passed.

The [integrated 12-row sweep](campaign3-as-replay.json) on
[`de0c3fd`](https://github.com/ANRGUSC/wasm2lean/commit/de0c3fd54a39286fd2b8d8bb467ef677b010c336)
finished at the original 12 seconds per mapping. Lean accepted nine
unconditional proofs, two conditional proofs and both divergence witnesses.
The nested `insertionSort` comparison is unresolved. An initial Nanoda
export stalled under memory pressure. On a disk-backed retry, [Nanoda
accepted the entire bundle](campaign3-as-replay-nanoda.json), including the
conditional statements and both boundary controls. It checked 191,475
declarations with no type-checking errors and one warning while printing
axioms. The [registered commands](../loop-frozen/README.md#automatic-proof-sweep)
replay both stages. No held-out input was used for this sweep.
