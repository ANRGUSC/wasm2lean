#!/usr/bin/env bash
# Build only the dependencies for one group of the full regression.
# Run in a fresh checkout with Lean, Rust 1.97, clang 18, Zig 0.14.1 (wheel),
# Node 22, WABT 1.0.37 and the tools from tools/fetch_ci_tools.sh.
set -euo pipefail
cd "$(dirname "$0")/.."
group=${1:?missing group}
prefix=${2:?missing run name}
export WASM_TOOLS=${WASM_TOOLS:-"$PWD/tools/wasm-tools/wasm-tools"}
export WASMTIME=${WASMTIME:-"$PWD/tools/wasmtime/wasmtime"}
case "$group" in
  core)
    python3 bench/ci_build.py
    python3 bench/spec.py fetch
    steps=inplace,trap-store,spec,spec-cps,controls ;;
  corpus|summaries|props-dev|props-heldout)
    python3 bench/build.py
    case "$group" in
      corpus) steps=dev,heldout ;;
      summaries) steps=summaries-dev,summaries-heldout ;;
      *) steps=$group ;;
    esac ;;
  generated)
    python3 bench/fuzz.py 300 40
    steps=fuzz ;;
  wild)
    d=$(mktemp -d)
    npm install --prefix "$d" --ignore-scripts --no-audit --no-fund hash-wasm@4.13.0 xxhash-wasm@1.1.0 source-map@0.8.0 es-module-lexer@3.0.6 cjs-module-lexer@2.3.0
    python3 -I bench/wild_fetch.py "$d/node_modules" bench/wild
    steps=wild ;;
  floats)
    python3 bench/tracks/floats/build.py
    steps=floats-dev,floats-heldout ;;
  floats-ood)
    python3 -I bench/fetch_npm.py bench/tracks/floats/ood.json bench/build/ood-floats
    steps=floats-ood ;;
  simd)
    python3 bench/tracks/simd/build.py
    steps=simd-ops,simd-dev,simd-heldout ;;
  operations)     # tables, validation, the WASI suite: also in bench/ci.sh, here to complete the table
    python3 bench/ci_build.py
    python3 bench/spec.py fetch
    steps=validate-fuzz,table-ops,wasi-suite,wasi-suite-base,wasi-fuzz ;;
  large-dev)
    python3 bench/tracks/large/build.py
    steps=large-dev ;;
  wasi-dev|wasi-heldout)
    sh tools/fetch_wasi_tools.sh
    python3 bench/tracks/wasi/build.py
    steps=$group
    if [[ $group == wasi-dev ]]; then steps=wasi-divergent,wasi-dev; fi ;;
  wasi-ood)
    python3 -I bench/wasi_fetch.py
    steps=wasi-ood ;;
  rust)
    python3 bench/tracks/rust/build.py
    steps=rust-dev,rust-heldout ;;
  rustwasi-dev|rustwasi-heldout)
    python3 bench/tracks/rustwasi/build.py
    steps=$group ;;
  link)
    sh tools/fetch_wasi_tools.sh
    python3 bench/spec.py fetch
    python3 bench/tracks/multi/build.py
    python3 bench/fuzz.py 300 0
    python3 bench/fuzz_link.py 300 0
    steps=link ;;
  *) echo "Unknown regression group: $group" >&2; exit 2 ;;
esac
# Give every resumed pass the same time and proof limits per module. Large
# groups may need another invocation. Never retry a completed failed verdict.
for attempt in 1 2 3; do
    rc=0
    timeout --kill-after=15s 6900s python3 -u bench/regress.py --name "$prefix" --steps "$steps" || rc=$?
    if [[ $rc != 124 ]]; then exit "$rc"; fi
    case "$group" in
        props-*|large-dev|rustwasi-*|wasi-*) echo 'Resuming the interrupted group' ;;
        *) exit "$rc" ;;
    esac
done
exit 124
