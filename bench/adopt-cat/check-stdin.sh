#!/bin/sh
# Actual Rust Stdin::read loop-control scope of canonical uutils.
set -eu
wasm=$1
out=$2
here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
cli=${WASM2LEAN_CLI:-wasm2lean}
digest=316191156f08cebc9c0f3e1046a5e1163a316a17fc9810c0db82f19ee7f95fa0
mkdir -p "$out"
"$cli" check "$wasm" --expect-input-sha256 "$digest" --keep-custom -n Coreutils \
  --func 17 --func 47 --func 767 --func 768 --func 777 --func 778 --no-callees \
  -d "$out" --timeout 1500 --ready-schedule -j 2 \
  --profile "$out/stdin-profile.json" --report "$out/stdin-lift.json"
python3 - "$here" "$out" <<'PY'
from pathlib import Path
import json
import sys

here, out = map(Path, sys.argv[1:])
r = json.loads((out / "stdin-lift.json").read_text())
if not r["check"]["certified"] or r["check"]["scope"] != [17, 47, 767, 768, 777, 778]:
    raise SystemExit("incomplete exact-byte Rust stdin lifting scope")
parts = ["import Coreutils\n"]
for path in ("CatLoop.lean", "CatStdinLoop.lean"):
    parts += ["\n".join(x for x in (here / path).read_text().splitlines() if not x.startswith("import ")) + "\n"]
(out / "StdinControlProof.lean").write_text("\n".join(parts))
PY
"$cli" lean "$out/StdinControlProof.lean" -d "$out" --timeout 300 > "$out/stdin-axioms.log"
cat "$out/stdin-axioms.log"
for fact in stdin_positive_control stdin_eof_control stdin_read_success; do
  grep -Fq "CatStdinLoop.$fact: proved, kernel only" "$out/stdin-axioms.log"
done
