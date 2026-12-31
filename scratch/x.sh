cd lean; lake build Wasm2Lean.Contract.Auto > /dev/null 2>&1
for f in "0 66576 8 8" "1 66576 8"; do echo "function $f"; timeout 200 lake env lean --run ../scratch/Probe.lean ../bench/contracts/example-rounds/rounds.wasm $f; done
