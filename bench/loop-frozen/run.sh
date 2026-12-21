#!/bin/sh
# Exact frozen development pair, not an exhaustive loop benchmark run.
set -eu
cd "$(dirname "$0")/../.."
root=$(pwd)
work=${W2L_FILL_WORK:-$(mktemp -d)}
if [ -z "${W2L_FILL_WORK:-}" ]; then
    trap 'rm -rf "$work"' EXIT HUP INT TERM
else
    mkdir -p "$work"
    work=$(cd "$work" && pwd)
fi
asc="${ASC:-$root/tools/node_modules/.bin/asc}"
for level in 0 3; do
    case "$level" in
        0) expected=4dbfcfd056c81c542255a8e5ab4b57c0f5c698fcb47a9844c8e20b6b0bb358c4 ;;
        3) expected=75e487df04612f8915ff1a1a4b3260cc7a65d8f83b73d606f45f0e341554a21f ;;
    esac
    wasm="$work/as_memory__asc-O$level.wasm"
    "$asc" bench/src/as/as_memory.ts -o "$wasm" --runtime stub "-O$level" --initialMemory 1 --exportTable
    for symbol in fillInc sum; do
        if [ "$symbol" = fillInc ]; then prefix=Fill; else prefix=Sum; fi
        name="${prefix}O$level"
        python3 -m wasm2lean check "$wasm" --func "$symbol" --keep-custom --expect-input-sha256 "$expected" \
            -n "$name" -d "$work" --timeout 1200 --report "$work/$name.json"
    done
done
(
    cd "$work"
    export LEAN_PATH="$root/lean/.lake/build/lib/lean:$work"
    export ELAN_TOOLCHAIN="$(cat "$root/lean/lean-toolchain")"
    lean=lean
    if [ -n "${LEAN_BIN:-}" ]; then lean="$LEAN_BIN/lean"; fi
    for p in SignedLoopRank FillProof FillSufficient SumProof SumSufficient; do
        cp "$root/bench/loop-frozen/$p.lean" "$work/$p.lean"
        "$lean" -o "$p.olean" "$p.lean"
    done
)
# Audit a newly synthesized certificate on each actual frozen pair. Both use
# the full result at common fuel; these do not replace sufficient-fuel proofs.
for label in Fill Sum; do
    case "$label" in Fill) a=f1; b=f3 ;; Sum) a=f0; b=f1 ;; esac
    LEAN_PATH="$root/lean/.lake/build/lib/lean:$work" ELAN_TOOLCHAIN="$(cat "$root/lean/lean-toolchain")" \
        python3 bench/campaign3_lockstep.py "$work/${label}O0.lean" "$work/${label}O3.lean" \
          --left-function "$a" --right-function "$b" --out "$work/Auto$label.lean" \
          --report "$work/Auto$label.json" --lean "${LEAN_BIN:+$LEAN_BIN/}lean"
done

# A synthetic semantic control, deliberately outside all frozen denominators.
# Same signature, same loop structure, different value written to memory.
sed 's/, v + i);/, v + i + 1);/' bench/src/as/as_memory.ts > "$work/mutated.ts"
"$asc" "$work/mutated.ts" --runtime stub -O3 --initialMemory 1 --exportTable -o "$work/mutated.wasm"
python3 -m wasm2lean check "$work/mutated.wasm" --func fillInc --keep-custom \
  -n Mutated -d "$work" --timeout 1200 --report "$work/Mutated.json"
if LEAN_PATH="$root/lean/.lake/build/lib/lean:$work" ELAN_TOOLCHAIN="$(cat "$root/lean/lean-toolchain")" \
    python3 bench/campaign3_lockstep.py "$work/FillO0.lean" "$work/Mutated.lean" \
      --left-function f1 --right-function f3 --out "$work/AutoMutation.lean" --report "$work/AutoMutation.json" \
      --lean "${LEAN_BIN:+$LEAN_BIN/}lean" --max-mappings 1; then
    echo "The proof generator accepted a changed memory result." >&2
    exit 1
fi
python3 - "$work" <<'PY'
import json
from pathlib import Path
import sys

work = Path(sys.argv[1])
report = json.loads((work / "AutoMutation.json").read_text())
assert report["status"] == "unresolved" and report["attempts"] == 1, report
assert not (work / "AutoMutation.lean").exists()
PY
