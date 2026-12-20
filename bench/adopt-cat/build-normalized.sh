#!/bin/sh
# Build a separate reproducibility target from the exact upstream checkout.
# This never replaces, or silently claims identity with, older certificates.
set -eu
here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
if [ "$#" -ne 2 ]; then
    echo "usage: $0 CLEAN_UPSTREAM_CHECKOUT BUILD_DIRECTORY" >&2
    exit 2
fi
src=$(CDPATH='' cd -- "$1" && pwd -P)
mkdir -p "$2"
target=$(CDPATH='' cd -- "$2" && pwd -P)
wanted=07b76df463390fd56856725201ae52df5df0a063
expected=316191156f08cebc9c0f3e1046a5e1163a316a17fc9810c0db82f19ee7f95fa0
[ "$(git -C "$src" rev-parse HEAD)" = "$wanted" ] &&
    [ -z "$(git -C "$src" status --porcelain)" ] || {
    echo "Expected a clean uutils checkout at $wanted" >&2
    exit 1
}
home=${CARGO_HOME:-"$HOME/.cargo"}
mkdir -p "$home"
home=$(CDPATH='' cd -- "$home" && pwd -P)
us=$(printf '\037')
export CARGO_HOME="$home" CARGO_TARGET_DIR="$target" RUSTUP_TOOLCHAIN=1.97.0
export CARGO_ENCODED_RUSTFLAGS="--remap-path-prefix=$src=/src/coreutils${us}--remap-path-prefix=$target=/target${us}--remap-path-prefix=$home=/cargo"
unset RUSTFLAGS
# Opt-in reproducibility control for the already frozen bytes. The unmodified
# upstream build remains useful as the before comparison and is not replaced.
if [ "${W2L_LOCK_LOCALE_ORDER:-0}" = 1 ]; then
    generator="$src/src/uucore/build.rs"
    saved=$(mktemp)
    cp "$generator" "$saved"
    restore() { cp "$saved" "$generator"; rm -f "$saved"; }
    trap restore EXIT
    trap 'exit 130' INT
    trap 'exit 143' TERM
    python3 "$here/lock-locale-order.py" "$generator" "$here/locale-order.txt"
fi
cd "$src"
rustc --version | grep '^rustc 1\.97\.0 '
cargo build --locked --release --target wasm32-wasip1 --no-default-features --features cat --bin coreutils -j 2
wasm="$target/wasm32-wasip1/release/coreutils.wasm"
python3 - "$wasm" "$expected" <<'PY'
import hashlib
from pathlib import Path
import sys

wasm, expected = Path(sys.argv[1]), sys.argv[2]
actual = hashlib.sha256(wasm.read_bytes()).hexdigest()
print(f"{actual}  {wasm}")
if actual != expected:
    raise SystemExit("Different raw bytes; record this as a different build, not the frozen certificate target.")
PY
