#!/bin/sh
# Regenerate the lifted inputs of the showcase proofs (run from the repository root
# after `python3 bench/build.py`).
set -e
python3 -m wasm2lean bench/build/c/gcd_lcm__clang-O2.wasm      -o lean/Showcase/GcdO2.lean      -n GcdO2
python3 -m wasm2lean bench/build/c/arith_basic__clang-O2.wasm  -o lean/Showcase/ArithClang.lean -n ArithClang
python3 -m wasm2lean bench/build/c/arith_basic__zigcc-O2.wasm  -o lean/Showcase/ArithZig.lean   -n ArithZig
# workstream D: an unoptimised build, with its stack-free summaries
python3 -m wasm2lean bench/build/c/structs__clang-O0.wasm      -o lean/Showcase/StructsO0.lean  -n StructsO0
python3 -m wasm2lean.props stackfree bench/build/c/structs__clang-O0.wasm -n StructsO0 \
    --emit lean/Showcase/StructsO0Summaries.lean --import Showcase.StructsO0
