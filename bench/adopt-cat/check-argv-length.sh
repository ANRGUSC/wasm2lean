#!/bin/sh
# Exact compiled argv length for the modeled cat command.
set -eu
wasm=$1
mkdir -p "$2"
out=$(CDPATH='' cd -- "$2" && pwd)
here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
top=$(CDPATH='' cd -- "$here/../.." && pwd)
cli=${WASM2LEAN_CLI:-wasm2lean}
digest=316191156f08cebc9c0f3e1046a5e1163a316a17fc9810c0db82f19ee7f95fa0
"$cli" check "$wasm" --expect-input-sha256 "$digest" --keep-custom -n Coreutils \
  --func 810 --no-callees --ready-schedule -j 1 \
  -d "$out" --timeout 1500 --report "$out/argv-length-lift.json"
(cd "$top/lean" && lake build Showcase.WasiFrameWrites)
export LEAN_PATH="$out:$top/lean/.lake/build/lib/lean"
lean -j 1 "$here/CatArgvLength.lean" > "$out/argv-length-axioms.log"
cat "$out/argv-length-axioms.log"
python3 - "$out/argv-length-axioms.log" <<'PY'
from pathlib import Path
import re
import sys
log = Path(sys.argv[1]).read_text()
for name in ("length_of_cat", "length_after_canonical_argv_write"):
    m = re.search(r"^'CatArgvLength\." + name + r"' depends on axioms: \[([^\]]+)\]$", log, re.M)
    if not m or not set(map(str.strip, m[1].split(","))) <= {"Classical.choice", "Quot.sound", "propext"}:
        raise SystemExit("compiled argv length kernel-only gate failed: " + name)
PY
