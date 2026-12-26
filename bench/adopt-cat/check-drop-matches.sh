#!/bin/sh
# Generate a candidate startup destructor path from the exact guest and V8
# frames, then independently check its memory reads and lifted equations.
# Usage: check-drop-matches.sh WASM FRAMES EXISTING_LIFT BUILD_DIRECTORY
set -eu
[ "$#" -eq 4 ] || { echo "usage: $0 WASM FRAMES EXISTING_LIFT BUILD_DIRECTORY" >&2; exit 2; }
wasm=$(realpath "$1")
frames=$(realpath "$2")
lift=$(realpath "$3")
mkdir -p "$4"
out=$(realpath "$4")
here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
top=$(CDPATH='' cd -- "$here/../.." && pwd)
cd "$top/lean"
lake build Wasm2Lean Showcase.AbstractCalls
export LEAN_PATH="$out:$lift:$top/lean/.lake/build/lib/lean"
python3 "$here/guest_trace_lean.py" "$wasm" "$out" --frames "$frames"
for mod in CatHeapTrace CatStartupTrace; do
  lean -j 1 -o "$out/$mod.olean" "$here/$mod.lean" > "$out/$mod-axioms.log"
done
for mod in CatDropMatchesData CatDropMatches; do
  lean -j 1 -o "$out/$mod.olean" "$out/$mod.lean" > "$out/$mod-axioms.log"
done
python3 - "$out" <<'PY'
import re
import sys
from pathlib import Path
out = Path(sys.argv[1])
allowed = {"propext", "Classical.choice", "Quot.sound"}
expected = {
    "CatStartupTrace": ["CatStartupTrace.Path.sound", "CatStartupTrace.Snapshot.applyPath_sound"],
    "CatDropMatchesData": ["CatDropMatchesData.verified"],
    "CatDropMatches": ["CatDropMatches.run0", "CatDropMatches.run_model", "CatDropMatches.run_stable"],
}
for mod, names in expected.items():
    log=(out/(mod+"-axioms.log")).read_text()
    print(log,end="")
    for name in names:
        pattern = r"^'" + re.escape(name) + r"' depends on axioms: \[([^\]]*)\]$"
        match = re.search(pattern, log, re.M)
        if not match or not set(filter(None, map(str.strip, match[1].split(",")))) <= allowed:
            raise SystemExit("startup destructor kernel-only gate failed: " + name)
PY
