#!/bin/sh
# Regenerate the lifted inputs of the showcase proofs (run from the repository root
# after `python3 bench/build.py`).
set -e
python3 -m wasm2lean bench/build/c/gcd_lcm__clang-O2.wasm      -o lean/Showcase/GcdO2.lean      -n GcdO2
python3 -m wasm2lean bench/build/c/arith_basic__clang-O2.wasm  -o lean/Showcase/ArithClang.lean -n ArithClang
python3 -m wasm2lean bench/build/c/arith_basic__zigcc-O2.wasm  -o lean/Showcase/ArithZig.lean   -n ArithZig
