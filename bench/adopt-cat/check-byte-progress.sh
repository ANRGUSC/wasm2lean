#!/bin/sh
# Run after check-loop.sh using the checkedout source and pinned Lean.
set -eu
out=$(CDPATH='' cd -- "$1" && pwd)
here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
top=$(CDPATH='' cd -- "$here/../.." && pwd)
python3 - "$out" <<'PY'
import json
from pathlib import Path
import sys

r = json.loads((Path(sys.argv[1]) / "loop-lift.json").read_text())
h = "316191156f08cebc9c0f3e1046a5e1163a316a17fc9810c0db82f19ee7f95fa0"
if not r["check"]["certified"] or r["check"]["scope"] != [17, 767, 768, 777, 778]:
    raise SystemExit("missing canonical scoped kernel certificate")
if any(r["input_identity"][x] != h for x in ("raw_sha256", "certified_bytes_sha256")):
    raise SystemExit("certificate input is not the normalized uutils Wasm")
PY
cd "$top/lean"
lake build Showcase.WasiCopyStep
export LEAN_PATH="$out:$top/lean/.lake/build/lib/lean"
for f in CatWrappers CatLoop CatWasiLoop CatByteProgress; do
  cp "$here/$f.lean" "$out/$f.lean"
  (
    cd "$out"
    lean -o "$f.olean" "$f.lean" > "$f-axioms.log"
    cat "$f-axioms.log"
  )
done
python3 - "$out" <<'PY'
from pathlib import Path
import re
import sys

p = Path(sys.argv[1])
s = (p / "CatByteProgress-axioms.log").read_text()
required = ("positive_progress", "observed_eof", "drains_to_exact_eof")
for name in required:
    m = re.search(r"^'CatByteProgress\." + name + r"' depends on axioms: \[([^\]]+)\]$", s, re.M)
    if not m or not set(map(str.strip, m[1].split(","))) <= {"Classical.choice", "Quot.sound", "propext"}:
        raise SystemExit("exact guest kernel-only gate failed: " + name)
PY
