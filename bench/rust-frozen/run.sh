#!/bin/sh
# Rebuild one pre-existing frozen Rust development program, retaining all
# raw bytes of the original O1 and O3 builds.
set -eu
cd "$(dirname "$0")/../.."
root=$(pwd)
work=${W2L_RUST_WORK:-$(mktemp -d)}
if [ -z "${W2L_RUST_WORK:-}" ]; then
    trap 'rm -rf "$work"' EXIT HUP INT TERM
else
    mkdir -p "$work"
    work=$(cd "$work" && pwd)
fi
export RUSTUP_TOOLCHAIN=1.97.0
python3 bench/tracks/rust/build.py --programs n_iter n_assert
python3 bench/campaign3_rust_depth.py --programs n_assert n_iter --require-all --report "$work/CallDepth.json"
for l in 1 3; do
    wasm=bench/build/rust/nostd/n_iter__rustc-O$l.wasm
    case "$l" in
        1) expected=47061d1be29f827340912cd87a8925af10f19e1703f550f6f7430b95f43846d1 ;;
        3) expected=63a2c30f577442c97967dea45a8fdfe4f910eb586e0256520ce085b142f12773 ;;
    esac
    python3 -m wasm2lean check "$wasm" --func sum_even --keep-custom --expect-input-sha256 "$expected" \
        -n "EvenO$l" -d "$work" --timeout 1200 --report "$work/EvenO$l.json"
    if [ "$l" -eq 3 ]; then
        python3 -m wasm2lean check "$wasm" --func any_all --keep-custom --expect-input-sha256 "$expected" \
            -n AnyAllO3 -d "$work" --timeout 1200 --report "$work/AnyAllO3.json"
    fi
done
array_expected=9775801964c01038ef8f046fc3822aead992923489aa25b7ecd86c577e4bb76f
python3 -m wasm2lean check bench/build/rust/nostd/n_assert__rustc-O3.wasm     --func array_from --keep-custom --expect-input-sha256 "$array_expected"     -n ArrayO3 -d "$work" --timeout 1200 --report "$work/ArrayO3.json"
(
    cd "$work"
    export LEAN_PATH="$root/lean/.lake/build/lib/lean:$work"
    export ELAN_TOOLCHAIN="$(cat "$root/lean/lean-toolchain")"
    lean=lean
    if [ -n "${LEAN_BIN:-}" ]; then lean="$LEAN_BIN/lean"; fi
    for p in EvenPair EvenArithmetic EvenFinished EvenCompleted AnyAllFull ArrayProof; do
        cp "$root/bench/rust-frozen/$p.lean" "$work/$p.lean"
        "$lean" -o "$p.olean" "$p.lean"
    done
)
