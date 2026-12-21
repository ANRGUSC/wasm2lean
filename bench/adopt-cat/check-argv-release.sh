#!/bin/sh
# Exact two small-bin release paths; these are allocator leaves, not a whole guest proof.
set -eu
wasm=$1
mkdir -p "$2"
out=$(CDPATH='' cd -- "$2" && pwd)
here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
top=$(CDPATH='' cd -- "$here/../.." && pwd)
cli=${WASM2LEAN_CLI:-wasm2lean}
digest=316191156f08cebc9c0f3e1046a5e1163a316a17fc9810c0db82f19ee7f95fa0
"$cli" check "$wasm" --expect-input-sha256 "$digest" --keep-custom -n Coreutils \
  --func 816 --func 817 --no-callees --ready-schedule -j 1 \
  -d "$out" --timeout 1500 --report "$out/argv-release-lift.json"
export LEAN_PATH="$out:$top/lean/.lake/build/lib/lean"
{
  lean -j 1 "$here/CatArgvRelease.lean"
  lean -j 1 "$here/CatArgvReturnDrop.lean"
} > "$out/argv-release-axioms.log"
cat "$out/argv-release-axioms.log"
python3 - "$out/argv-release-axioms.log" <<'PY'
from pathlib import Path
import re
import sys
proofs = Path(sys.argv[1]).read_text()
for case in ("first_pointer_release_body", "first_pointer_release",
             "second_string_release_body", "second_string_release"):
    verdict = re.search(r"^'CatArgvRelease\." + case + r"' depends on axioms: \[([^\]]+)\]$", proofs, re.M)
    if not verdict or not set(map(str.strip, verdict[1].split(","))) <= {"Classical.choice", "Quot.sound", "propext"}:
        raise SystemExit("allocator release kernel-only gate failed: " + case)
for case in ("old_vector_drop_body", "old_vector_drop"):
    verdict = re.search(r"^\x27CatArgvReturnDrop\." + case + r"\x27 depends on axioms: \[([^\]]+)\]$", proofs, re.M)
    if not verdict or not set(map(str.strip, verdict[1].split(","))) <= {"Classical.choice", "Quot.sound", "propext"}:
        raise SystemExit("old vector drop kernel-only gate failed: " + case)
PY
