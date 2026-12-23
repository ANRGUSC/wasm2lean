#!/bin/sh
# Fresh exact-input candidate replay. This is a component proof, not the
# whole default cat theorem.
set -eu
[ "$#" -eq 2 ] || { echo "usage: $0 WASM NEW_WORK_DIRECTORY" >&2; exit 2; }
wasm=$(realpath "$1")
[ ! -e "$2" ] || { echo "use a fresh work directory" >&2; exit 2; }
mkdir -p "$2"
work=$(realpath "$2")
here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
root=$(CDPATH='' cd -- "$here/../.." && pwd)
cd "$root"
export ELAN_TOOLCHAIN="$(cat lean/lean-toolchain)"
export WASM2LEAN_LEAN_DIR="$root/lean"
(cd lean && lake build Wasm2Lean Showcase.AbstractCalls)
python3 - "$wasm" "$work/lift" <<'PY'
import json, subprocess, sys
from pathlib import Path
sys.path.insert(0, 'bench/adopt-cat')
import replay
wasm, out = map(Path, sys.argv[1:])
out.mkdir()
cmd = [sys.executable, '-m', 'wasm2lean', 'check', str(wasm),
       '--expect-input-sha256', replay.DIGEST, '--keep-custom', '-n', 'Coreutils',
       '--no-callees', '--ready-schedule', '-j', '2', '-d', str(out),
       '--timeout', '2400', '--report', str(out/'lift.json')]
for f in replay.SCOPE: cmd += ['--func', str(f)]
subprocess.run(cmd, check=True)
replay.verify_lift(json.loads((out/'lift.json').read_text()))
PY
export LEAN_PATH="$work/lift:$root/lean/.lake/build/lib/lean"
for mod in CatByteTrace CatStartupCopy CatGrowingTrace CatSnapshotCompact CatGrowingCheckpoint CatCopyChunks CatGrowingUntouched CatFillWrites; do
  cp "$here/$mod.lean" "$work/lift/"
  (cd "$work/lift" && lean -j 1 -o "$mod.olean" "$mod.lean" > "$mod.log" 2>&1) || {
    cat "$work/lift/$mod.log" >&2; exit 1;
  }
done
python3 "$here/guest_locale660_lean.py" "$wasm" "$work/candidate"
sh "$here/check-locale660-candidate.sh" "$work/candidate" all
