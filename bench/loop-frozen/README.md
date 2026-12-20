# First frozen memory-loop comparison: AssemblyScript fillInc

The original development benchmark contains this comparison under
`as/as_memory/asc-O0` and `as/as_memory/asc-O3`. The two modules are distinct
but the `fillInc` symbols lower to the same normalized loop. They have
different function indices (1 and 3). We rebuild from the original
AssemblyScript source with the original compiler flags and check the exact
raw byte digests before lifting either relevant export.

`FillProof.fillInc_same_fuel` proves equality of the complete execution
result for every shared fuel, all 32-bit arguments, and all initial memories
and modeled worlds. It includes traps and the stores that happen before a
trap. It is deliberately not a statement about independent small fuel
budgets or a claim that every execution terminates. The script is a manual
first proof for a frozen benchmark pair, not automated invariant synthesis.

```sh
(cd tools && npm ci)
(cd lean && lake build Wasm2Lean)
W2L_FILL_WORK=/absolute/path/to/evidence sh bench/loop-frozen/run.sh
python3 bench/nanoda.py FillSufficient --build-dir /absolute/path/to/evidence
```

Leave out the last line if the independent checker's executables are
unavailable. The Lean kernel and independent replay outcomes are reported
separately.
