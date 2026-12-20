#!/bin/sh
# Exact selected Rust empty-writer flush with its exact result tag.
set -eu
wasm=$1
mkdir -p "$2"
out=$(CDPATH='' cd -- "$2" && pwd)
here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
top=$(CDPATH='' cd -- "$here/../.." && pwd)
cli=${WASM2LEAN_CLI:-wasm2lean}
digest=316191156f08cebc9c0f3e1046a5e1163a316a17fc9810c0db82f19ee7f95fa0
"$cli" check "$wasm" --expect-input-sha256 "$digest" --keep-custom -n Coreutils \
  --func 53 --no-callees --ready-schedule -j 1 \
  -d "$out" --timeout 1500 --report "$out/empty-flush-lift.json"
(cd "$top/lean" && lake build Showcase.WasiFrameWrites)
export LEAN_PATH="$out:$top/lean/.lake/build/lib/lean"
lean -j 1 "$here/CatRuntimeEmptyFlush.lean" > "$out/empty-flush-axioms.log"
cat "$out/empty-flush-axioms.log"
python3 - "$out" <<'PY'
import re
import sys
from pathlib import Path

log = (Path(sys.argv[1]) / "empty-flush-axioms.log").read_text()
names = ("empty_flush", "empty_result_tag")
for name in names:
    m = re.search(r"^'CatRuntimeEmptyFlush\." + name + r"' depends on axioms: \[([^\]]+)\]$", log, re.M)
    if not m or not set(map(str.strip, m[1].split(","))) <= {"Classical.choice", "Quot.sound", "propext"}:
        raise SystemExit("empty runtime flush kernel-only gate failed: " + name)
PY
