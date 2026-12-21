#!/bin/sh
# Synthetic exact-byte control; never part of the frozen loop denominator.
set -eu
cd "$(dirname "$0")/../.."
root=$(pwd)
work=${W2L_WIDE_WORK:-$(mktemp -d)}
if [ -z "${W2L_WIDE_WORK:-}" ]; then
    trap 'rm -rf "$work"' EXIT HUP INT TERM
else
    mkdir -p "$work"
    work=$(cd "$work" && pwd)
fi
export LEAN_PATH="$work:$root/lean/.lake/build/lib/lean"
export ELAN_TOOLCHAIN="$(cat lean/lean-toolchain)"
lean=${LEAN_BIN:+$LEAN_BIN/}lean
python3 bench/loop-wide/fixture.py "$work"
for name in WideA WideB WideChanged; do
    case "$name" in
        WideA) sha=a6e51141a1ba48be270f192bf22842362cd65ee0b3768b487f2ee6e3aeb6769c ;;
        WideB) sha=38dd72cce5b6ab47117e8d4a4a251caf0b97875fcaa2f4eca9c01151dd3adb9e ;;
        WideChanged) sha=71d8ccb9392a642bd1d5f1d6461df202132e955be2df8e914d67b9ace4d3ab53 ;;
    esac
    python3 -m wasm2lean check "$work/$name.wasm" --keep-custom --expect-input-sha256 "$sha" \
        -n "$name" -d "$work" --report "$work/$name-lift.json"
done
prove() {
    target=$1; name=$2; shift 2
    python3 bench/campaign3_lockstep.py "$work/WideA.lean" "$work/$target.lean" \
        --left-function f0 --right-function f0 --out "$work/$name.lean" \
        --report "$work/$name.json" --lean "$lean" --seconds-per-mapping 15 "$@"
}
prove WideB WideProof
prove WideB WideRanked --ranked
if prove WideChanged WideFalse; then
    echo "changed loop unexpectedly certified" >&2
    exit 1
fi
"$lean" bench/loop-wide/WideControl.lean > "$work/refutation.log"
cat "$work/refutation.log"
python3 - "$work" <<'PY'
import json, re, sys
from pathlib import Path
work = Path(sys.argv[1])
good = json.loads((work / "WideProof.json").read_text())
ranked = json.loads((work / "WideRanked.json").read_text())
bad = json.loads((work / "WideFalse.json").read_text())
assert good["status"] == "proved:kernel" and good["mapping"] == [0,8,7,6,5,4,3,2,1]
assert good["attempts"] == 1 and good["variant"] == "whole-result-shared-fuel"
assert ranked["status"] == "proved:kernel" and ranked["mapping"] == good["mapping"]
assert ranked["attempts"] == 1 and ranked["assumptions"] == []
assert ranked["variant"] == "whole-result-independent-adequate-fuel"
assert bad["status"] == "unresolved" and bad["attempts"] == 8
log = (work / "refutation.log").read_text()
for name in ("original_one", "changed_one"):
    m = re.search(r"^'WideControl\." + name + r"' depends on axioms: \[([^\]]+)\]$", log, re.M)
    assert m and set(map(str.strip, m[1].split(","))) <= {"Classical.choice","Quot.sound","propext"}
PY
