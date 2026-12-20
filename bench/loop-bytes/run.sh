#!/bin/sh
# Verify two exact Wasm loop binaries. This is a regression control, not a
# result on the original loop-comparison benchmark.
set -eu
cd "$(dirname "$0")/../.."
root=$(pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT HUP INT TERM
wat="${WAT2WASM:-$root/tools/node_modules/.bin/wat2wasm}"
for arm in A B; do
    "$wat" "$root/bench/loop-bytes/$arm.wat" -o "$work/$arm.wasm"
    case "$arm" in
        A) expected=aafa69ce15c6bdceeae018c8ae19eecd6d4da7a76797967d3e16ddf6c86b398a ;;
        B) expected=71e9ed22235f91f258aa066e898e54cd5726f927c8646faa31142fded5784d8e ;;
    esac
    python3 -m wasm2lean check "$work/$arm.wasm" --keep-custom --expect-input-sha256 "$expected" \
        -n "LoopBytes$arm" -d "$work"
done
(
    cd lean
    export LEAN_PATH="$root/lean/.lake/build/lib/lean:$work"
    if [ -n "${LEAN_BIN:-}" ]; then
        "$LEAN_BIN/lean" "$root/bench/loop-bytes/LoopBytesProof.lean"
    else
        lean "$root/bench/loop-bytes/LoopBytesProof.lean"
    fi
)
