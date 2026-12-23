#!/bin/sh
# Regenerate the lifted inputs of the showcase proofs (run from the repository root
# after `python3 bench/build.py`).
set -e
python3 -m wasm2lean bench/build/c/gcd_lcm__clang-O2.wasm      -o lean/Showcase/GcdO2.lean      -n GcdO2
python3 -m wasm2lean bench/build/c/arith_basic__clang-O2.wasm  -o lean/Showcase/ArithClang.lean -n ArithClang
python3 -m wasm2lean bench/build/c/arith_basic__zigcc-O2.wasm  -o lean/Showcase/ArithZig.lean   -n ArithZig
# the auto-vectorised sum (after `python3 bench/tracks/simd/build.py`); the proof is in VectorSum.lean
python3 -m wasm2lean bench/build/simd/c/va_sum__clang-O2.wasm  -o lean/Showcase/VectorSumO2.lean -n VectorSumO2 --func sum
# workstream D: an unoptimised build, with its stack-free summaries
python3 -m wasm2lean bench/build/c/structs__clang-O0.wasm      -o lean/Showcase/StructsO0.lean  -n StructsO0
python3 -m wasm2lean.props stackfree bench/build/c/structs__clang-O0.wasm -n StructsO0 \
    --emit lean/Showcase/StructsO0Summaries.lean --import Showcase.StructsO0
# workstream G: two programs of several modules, each module lifted once, with their link certificates
# (after `python3 bench/tracks/multi/build.py`); the proofs are in Linked.lean
M=bench/build/multi
python3 -m wasm2lean link math=$M/func_import/wat/0_math.wasm main=$M/func_import/wat/1_main.wasm \
    -o lean/Showcase --name LinkAffine --import-prefix Showcase. --no-check
python3 -m wasm2lean link base=$M/chain3/wat/0_base.wasm mid=$M/chain3/wat/1_mid.wasm main=$M/chain3/wat/2_main.wasm \
    -o lean/Showcase --name LinkChain --import-prefix Showcase. --no-check
