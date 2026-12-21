#!/bin/sh
# Canonical compiled startup dispatch; not a normal-exit or argv proof.
set -eu
wasm=$1
out=$2
here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
cli=${WASM2LEAN_CLI:-wasm2lean}
digest=316191156f08cebc9c0f3e1046a5e1163a316a17fc9810c0db82f19ee7f95fa0
mkdir -p "$out"
"$cli" check "$wasm" --expect-input-sha256 "$digest" --keep-custom -n Coreutils \
  --func 16 --func 97 --func 99 --func 126 --no-callees -d "$out" --timeout 1400 \
  --ready-schedule -j 2 --profile "$out/entry-profile.json" --report "$out/entry-lift.json"
"$cli" lean "$here/CatEntry.lean" -d "$out" --timeout 300 > "$out/entry-axioms.log"
cat "$out/entry-axioms.log"
for name in main_slot applet_slot trampoline_main start_guard start_zero_return \
  dispatch_cat main_ready_return select_cat_after_locale; do
  grep -Fq "CatEntry.$name: proved, kernel only" "$out/entry-axioms.log"
done
