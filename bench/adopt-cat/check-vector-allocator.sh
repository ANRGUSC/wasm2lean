#!/bin/sh
# Exact compiled Rust vector allocator direct ABI branch.
set -eu
wasm=$1
mkdir -p "$2"
out=$(CDPATH='' cd -- "$2" && pwd)
here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
top=$(CDPATH='' cd -- "$here/../.." && pwd)
cli=${WASM2LEAN_CLI:-wasm2lean}
digest=316191156f08cebc9c0f3e1046a5e1163a316a17fc9810c0db82f19ee7f95fa0
"$cli" check "$wasm" --expect-input-sha256 "$digest" --keep-custom -n Coreutils \
  --func 22 --func 821 --func 822 --no-callees --ready-schedule -j 1 \
  -d "$out" --timeout 1500 --report "$out/vector-allocator-lift.json"
(cd "$top/lean" && lake build Wasm2Lean)
export LEAN_PATH="$out:$top/lean/.lake/build/lib/lean"
lean -j 1 "$here/CatVectorAllocate.lean" > "$out/vector-allocator-axioms.log"
cat "$out/vector-allocator-axioms.log"
python3 - "$out/vector-allocator-axioms.log" <<'PY'
from pathlib import Path
import re
import sys
log = Path(sys.argv[1]).read_text()
m = re.search(r"^'CatVectorAllocate\.vector_allocator_uses_actual_malloc' depends on axioms: \[([^\]]+)\]$", log, re.M)
if not m or not set(map(str.strip, m[1].split(","))) <= {"Classical.choice", "Quot.sound", "propext"}:
    raise SystemExit("Rust vector allocator ABI kernel-only gate failed")
PY
