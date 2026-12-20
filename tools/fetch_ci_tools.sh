#!/bin/sh
# Fetch the two prebuilt tools the fast regression subset (bench/ci.sh) needs besides Lean,
# Node and clang.  Nothing fetched here is committed.
#
#   sh tools/fetch_ci_tools.sh [DEST]          default DEST: tools/
#
#   DEST/wasm-tools/wasm-tools   wasm-tools 1.264.0: bench/spec.py turns the .wast files of the
#                                official suite into binaries with it ($WASM_TOOLS)
#   DEST/wasmtime/wasmtime       wasmtime 45.0.0, the command line runtime
#   DEST/wasmtime-py             wasmtime 51.0.0, keeping instances live across calls
set -eu
DEST=${1:-$(dirname "$0")}
ARCH=$(uname -m)
case "$ARCH" in
  x86_64)  A=x86_64 ;;
  aarch64|arm64) A=aarch64 ;;
  *) echo "unsupported architecture $ARCH" >&2; exit 1 ;;
esac
UA=wasm2lean-bench-fetch
mkdir -p "$DEST"
if [ ! -x "$DEST/wasm-tools/wasm-tools" ]; then
  T=$(mktemp -d)
  curl -fsSL -A "$UA" -o "$T/wt.tar.gz" \
    "https://github.com/bytecodealliance/wasm-tools/releases/download/v1.264.0/wasm-tools-1.264.0-$A-linux.tar.gz"
  mkdir -p "$DEST/wasm-tools"
  tar -xzf "$T/wt.tar.gz" -C "$DEST/wasm-tools" --strip-components=1
  rm -rf "$T"
fi
if [ ! -x "$DEST/wasmtime/wasmtime" ]; then
  T=$(mktemp -d)
  curl -fsSL -A "$UA" -o "$T/wt.tar.xz" \
    "https://github.com/bytecodealliance/wasmtime/releases/download/v45.0.0/wasmtime-v45.0.0-$A-linux.tar.xz"
  mkdir -p "$DEST/wasmtime"
  tar -xJf "$T/wt.tar.xz" -C "$DEST/wasmtime" --strip-components=1
  rm -rf "$T"
fi
if [ ! -d "$DEST/wasmtime-py/wasmtime" ]; then
  python3 -m pip install --quiet --target "$DEST/wasmtime-py" wasmtime==51.0.0
fi
"$DEST/wasm-tools/wasm-tools" --version
"$DEST/wasmtime/wasmtime" --version
