#!/bin/sh
# Verify two exact Wasm loop binaries. This is a regression control, not a
# result on the original loop-comparison benchmark.
set -eu
cd "$(dirname "$0")/../.."
root=$(pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT HUP INT TERM
wat="${WAT2WASM:-$root/tools/node_modules/.bin/wat2wasm}"
for arm in A B Amem Bmem; do
    "$wat" "$root/bench/loop-bytes/$arm.wat" -o "$work/$arm.wasm"
    case "$arm" in
        A) name=LoopBytesA; expected=aafa69ce15c6bdceeae018c8ae19eecd6d4da7a76797967d3e16ddf6c86b398a ;;
        B) name=LoopBytesB; expected=71e9ed22235f91f258aa066e898e54cd5726f927c8646faa31142fded5784d8e ;;
        Amem) name=LoopMemA; expected=2e245cb7d2fb581318c766f8f7e442b0777e57b230bbf6fac9def35a3afc294c ;;
        Bmem) name=LoopMemB; expected=3e88fb954bad1c135e2609d78f5dc14b2a5c2412a64a4b2eb945ea2f62c54107 ;;
    esac
    python3 -m wasm2lean check "$work/$arm.wasm" --keep-custom --expect-input-sha256 "$expected" \
        -n "$name" -d "$work"
done
(
    cd lean
    export LEAN_PATH="$root/lean/.lake/build/lib/lean:$work"
    for proof in LoopBytesProof LoopMemoryProof; do
        if [ -n "${LEAN_BIN:-}" ]; then
            "$LEAN_BIN/lean" "$root/bench/loop-bytes/$proof.lean"
        else
            lean "$root/bench/loop-bytes/$proof.lean"
        fi
    done
)
