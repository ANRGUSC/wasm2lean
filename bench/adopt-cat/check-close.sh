#!/bin/sh
# Canonical compiled EOF close continuation; not a program entry/exit proof.
set -eu
wasm=$1
out=$2
here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
cli=${WASM2LEAN_CLI:-wasm2lean}
digest=316191156f08cebc9c0f3e1046a5e1163a316a17fc9810c0db82f19ee7f95fa0
mkdir -p "$out"
"$cli" check "$wasm" --expect-input-sha256 "$digest" --keep-custom -n Coreutils \
  --func 17 --func 767 --func 768 --func 770 --func 773 --func 777 --func 778 --func 790 \
  --no-callees -d "$out" --timeout 1400 --ready-schedule -j 2 \
  --profile "$out/close-profile.json" --report "$out/close-lift.json"
"$cli" lean "$here/CatClose.lean" -d "$out" --timeout 300 > "$out/close-axioms.log"
cat "$out/close-axioms.log"
for name in preopens_already_ready wasi_close posix_close_ready eof_close_to_outer_loop outer_done_to_cleanup; do
  grep -Fq "CatClose.$name: proved, kernel only" "$out/close-axioms.log"
done
