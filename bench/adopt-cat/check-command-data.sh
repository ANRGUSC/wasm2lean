#!/bin/sh
# Data-only certificate for the f18 command-construction candidate.
# Does NOT prove that the f18 continuation equations follow the path.
# Usage: check-command-data.sh WASM FRAMES EXISTING_LIFT BUILD_DIRECTORY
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
lake build Wasm2Lean Showcase.WasiCatArguments
export LEAN_PATH="$out:$lift:$top/lean/.lake/build/lib/lean"
python3 "$here/guest_command_data_lean.py" "$wasm" "$out" --frames "$frames"
for mod in CatByteTrace CatStartupCopy CatCopyChunks CatCommandFdstat; do
  lean -j 1 -o "$out/$mod.olean" "$here/$mod.lean"
done
check() {
  echo "Checking $1"
  lean -j 1 -o "$out/$1.olean" "$out/$1.lean"
}
check CatCommandConstructionPaths
i=0
while [ -f "$out/CatCommandConstructionDataPart$i.lean" ]; do
  check "CatCommandConstructionDataPart$i"
  i=$((i+1))
done
[ "$i" -eq 12 ] || { echo "unexpected construction data module count" >&2; exit 1; }
check CatCommandConstructionData
cat > "$out/CatCommandConstructionAudit.lean" <<'LEAN'
import CatCommandConstructionData
import CatCommandFdstat
import CatCopyChunks
#print axioms CatCommandConstructionData.verified
#print axioms CatCommandConstructionPaths.preserves_size
#print axioms CatCommandFdstat.stdout
#print axioms CatCommandFdstat.call
#print axioms CatCopyChunks.readJoinTo
#print axioms CatCopyChunks.applyCopy
LEAN
lean -j 1 "$out/CatCommandConstructionAudit.lean" > "$out/CatCommandConstructionAudit.log"
python3 - "$out/CatCommandConstructionAudit.log" <<'PY'
import re,sys
from pathlib import Path
log=Path(sys.argv[1]).read_text()
print(log,end="")
allowed={"propext","Classical.choice","Quot.sound"}
for name in ("CatCommandConstructionData.verified","CatCommandConstructionPaths.preserves_size",
             "CatCommandFdstat.stdout","CatCommandFdstat.call",
             "CatCopyChunks.readJoinTo","CatCopyChunks.applyCopy"):
    m=re.search(r"^'"+re.escape(name)+r"' depends on axioms: \[([^\]]*)\]$",log,re.M)
    no_axioms=re.search(r"^'"+re.escape(name)+r"' does not depend on any axioms$",log,re.M)
    if not no_axioms and (not m or not set(filter(None,map(str.strip,m[1].split(","))))<=allowed):
        raise SystemExit("kernel-only gate failed: "+name)
PY
echo "Checked construction data certificate only; no f18 execution claim."
