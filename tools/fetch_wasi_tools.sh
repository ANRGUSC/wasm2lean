#!/bin/sh
# Fetch the WASI tools the WASI track needs.  Nothing fetched here is committed.
#
#   sh tools/fetch_wasi_tools.sh [DEST]          default DEST: tools/
#
#   DEST/wasi-sdk     wasi-sdk 29 (clang 21 with wasi-libc), compiles the C programs of bench/tracks/wasi
#   DEST/wasmtime     wasmtime 45.0.0, one of the two reference runtimes of bench/wasi.py
#   DEST/wasmtime-py  the wasmtime embedding for Python (51.0.0, from PyPI): bench/live.py keeps
#                     instances alive with it, to read their memory and globals after a trap
#
# bench/tracks/wasi/build.py and bench/wasi.py look at $WASI_SDK and $WASMTIME first, then here;
# bench/live_wasmtime.py looks at $WASMTIME_PY first, then here.
# The Rust programs need `rustup target add wasm32-wasip1`; the Zig ones use the `ziglang` wheel.
set -eu
DEST=${1:-$(dirname "$0")}
ARCH=$(uname -m)
case "$ARCH" in
  x86_64)  SDK_ARCH=x86_64; WT_ARCH=x86_64 ;;
  aarch64|arm64) SDK_ARCH=arm64; WT_ARCH=aarch64 ;;
  *) echo "unsupported architecture $ARCH" >&2; exit 1 ;;
esac
UA=wasm2lean-bench-fetch
mkdir -p "$DEST"
if [ ! -x "$DEST/wasi-sdk/bin/clang" ]; then
  T=$(mktemp -d)
  curl -fsSL -A "$UA" -o "$T/sdk.tar.gz" \
    "https://github.com/WebAssembly/wasi-sdk/releases/download/wasi-sdk-29/wasi-sdk-29.0-$SDK_ARCH-linux.tar.gz"
  mkdir -p "$DEST/wasi-sdk"
  tar -xzf "$T/sdk.tar.gz" -C "$DEST/wasi-sdk" --strip-components=1
  rm -rf "$T"
fi
if [ ! -x "$DEST/wasmtime/wasmtime" ]; then
  T=$(mktemp -d)
  curl -fsSL -A "$UA" -o "$T/wt.tar.xz" \
    "https://github.com/bytecodealliance/wasmtime/releases/download/v45.0.0/wasmtime-v45.0.0-$WT_ARCH-linux.tar.xz"
  mkdir -p "$DEST/wasmtime"
  tar -xJf "$T/wt.tar.xz" -C "$DEST/wasmtime" --strip-components=1
  rm -rf "$T"
fi
if [ ! -d "$DEST/wasmtime-py/wasmtime" ]; then
  python3 -m pip install --quiet --target "$DEST/wasmtime-py" wasmtime==51.0.0
fi
"$DEST/wasi-sdk/bin/clang" --version | head -1
"$DEST/wasmtime/wasmtime" --version
python3 -c "import sys, importlib.metadata as m; sys.path.insert(0, sys.argv[1]); print('wasmtime-py', m.version('wasmtime'))" "$DEST/wasmtime-py"
