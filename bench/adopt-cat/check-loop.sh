#!/bin/sh
# Check the selected compiled loop and shims for the canonical uutils bytes.
# This is not a proof of entry from _start, or of all host and memory premises.
set -eu
wasm=$1
out=$2
here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
cli=${WASM2LEAN_CLI:-wasm2lean}
digest=316191156f08cebc9c0f3e1046a5e1163a316a17fc9810c0db82f19ee7f95fa0
mkdir -p "$out"
"$cli" check "$wasm" --expect-input-sha256 "$digest" --keep-custom -n Coreutils \
  --func 17 --func 767 --func 768 --func 777 --func 778 --no-callees -d "$out" --timeout 1300 \
  --ready-schedule -j 2 --profile "$out/loop-profile.json" --report "$out/loop-lift.json"
python3 - "$here" "$out" <<'PY'
import json
from pathlib import Path
import sys

here, out = map(Path, sys.argv[1:])
r = json.loads((out / "loop-lift.json").read_text())
if r["check"]["scope"] != [17, 767, 768, 777, 778] or not r["check"]["certified"]:
    raise SystemExit("incomplete exact-byte lifting scope")
if r["input_identity"]["raw_sha256"] != r["input_identity"]["certified_bytes_sha256"]:
    raise SystemExit("raw Wasm and lifted input differ")
# Lean imports must precede all commands. Combine unchanged declarations to
# run them through the packaged CLI without writing into its installed library.
parts = ["import Coreutils\n"]
for f in ("CatWrappers", "CatLoop", "CatWasiLoop"):
    source = (here / (f + ".lean")).read_text().splitlines()
    parts.append("\n".join(line for line in source if not line.startswith("import ")) + "\n")
(out / "GuestLoopProof.lean").write_text("\n".join(parts))
PY
"$cli" lean "$out/GuestLoopProof.lean" -d "$out" --timeout 300 > "$out/guest-loop-axioms.log"
cat "$out/guest-loop-axioms.log"
for fact in CatLoop.whole_write_iteration CatLoop.eof_branch CatLoop.short_write_retry \
  CatWasiLoop.whole_write_iteration_wasi; do
  grep -Fq "$fact: proved, kernel only" "$out/guest-loop-axioms.log"
done
