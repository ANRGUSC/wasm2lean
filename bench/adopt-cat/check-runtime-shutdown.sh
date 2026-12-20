#!/bin/sh
# Exact selected Rust shutdown equations and helper-contract composition.
set -eu
wasm=$1
mkdir -p "$2"
out=$(CDPATH='' cd -- "$2" && pwd)
here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
top=$(CDPATH='' cd -- "$here/../.." && pwd)
cli=${WASM2LEAN_CLI:-wasm2lean}
digest=316191156f08cebc9c0f3e1046a5e1163a316a17fc9810c0db82f19ee7f95fa0
"$cli" check "$wasm" --expect-input-sha256 "$digest" --keep-custom -n Coreutils \
  --func 126 --func 127 --func 816 --no-callees --ready-schedule -j 1 \
  -d "$out" --timeout 1500 --report "$out/shutdown-lift.json"
(cd "$top/lean" && lake build Wasm2Lean)
export LEAN_PATH="$out:$top/lean/.lake/build/lib/lean"
lean -j 1 "$here/CatRuntimeShutdown.lean" > "$out/shutdown-axioms.log"
cat "$out/shutdown-axioms.log"
python3 - "$out" <<'PY'
import re
import sys
from pathlib import Path

log = (Path(sys.argv[1]) / "shutdown-axioms.log").read_text()
names = ("successful_release_frame", "shutdown_prefix", "finish_shutdown", "real_release_call", "shutdown_via_empty_flush_and_release")
for name in names:
    m = re.search(r"^'CatRuntimeShutdown\." + name + r"' depends on axioms: \[([^\]]+)\]$", log, re.M)
    if not m or not set(map(str.strip, m[1].split(","))) <= {"Classical.choice", "Quot.sound", "propext"}:
        raise SystemExit("runtime shutdown kernel-only gate failed: " + name)
PY
