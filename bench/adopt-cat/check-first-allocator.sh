#!/bin/sh
# Exact cold prefix of the canonical compiled allocator.
set -eu
wasm=$1
mkdir -p "$2"
out=$(CDPATH='' cd -- "$2" && pwd)
here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
top=$(CDPATH='' cd -- "$here/../.." && pwd)
cli=${WASM2LEAN_CLI:-wasm2lean}
digest=316191156f08cebc9c0f3e1046a5e1163a316a17fc9810c0db82f19ee7f95fa0
"$cli" check "$wasm" --expect-input-sha256 "$digest" --keep-custom -n Coreutils \
  --func 813 --func 814 --no-callees --ready-schedule -j 1 \
  -d "$out" --timeout 1500 --report "$out/first-allocator-lift.json"
(cd "$top/lean" && lake build Wasm2Lean)
export LEAN_PATH="$out:$top/lean/.lake/build/lib/lean"
lean -j 1 "$here/CatFirstAllocation.lean" > "$out/first-allocator-axioms.log"
cat "$out/first-allocator-axioms.log"
python3 - "$out/first-allocator-axioms.log" <<'PY'
from pathlib import Path
import re
import sys
log = Path(sys.argv[1]).read_text()
for case in ("cold_prefix", "initializes_eight_bin_batches", "cold_setup_from_four_byte_request",
             "installs_actual_top_chunk", "top_split_returns_first", "initialized_bitmap_words",
             "cold_segment_limit", "initialized_topsize", "first_malloc_returns_actual_pointer",
             "warm_top_split_16", "second_malloc_returns_actual_pointer"):
    m = re.search(r"^'CatFirstAllocation\." + case + r"' depends on axioms: \[([^\]]+)\]$", log, re.M)
    if not m or not set(map(str.strip, m[1].split(","))) <= {"Classical.choice", "Quot.sound", "propext"}:
        raise SystemExit("first allocator kernel-only gate failed: " + case)
PY
