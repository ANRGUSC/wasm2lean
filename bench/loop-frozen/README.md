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

Run the registered benign original-development AssemblyScript slice (five
programs, 12 frozen pair identities, no held-out inputs):

```sh
PYTHONPATH=. python3 bench/campaign3_as_ranked_sweep.py /absolute/path/to/evidence
```

The generator recognises signed unit-increment guards, proposes a rank and a
cross-build local mapping, then checks the resulting statements in Lean. The
independent-fuel theorem includes a non-exhaustion guarantee at the stated
bound; supported traps do not count as fuel exhaustion. Inclusive upper
bounds require a separate non-wrapping premise. A compiled boundary theorem
checks that `fact` at signed maximum exhausts every budget; the conditional
proof is therefore not counted as an unconditional one. The JSON records each
checked binary's digest, exact identity, conditional premises and unresolved
candidates. It is a development slice, not a held-out effectiveness result.
