#!/bin/sh
# Combine canonical startup and both actual argv allocations in one kernel environment.
set -eu
wasm=$1
mkdir -p "$2"
out=$(CDPATH='' cd -- "$2" && pwd)
here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
top=$(CDPATH='' cd -- "$here/../.." && pwd)
cli=${WASM2LEAN_CLI:-wasm2lean}
digest=316191156f08cebc9c0f3e1046a5e1163a316a17fc9810c0db82f19ee7f95fa0
"$cli" check "$wasm" --expect-input-sha256 "$digest" --keep-custom -n Coreutils \
  --func 14 --func 16 --func 97 --func 99 --func 100 --func 126 --func 658 \
  --func 794 --func 798 --func 799 --func 810 --func 813 --func 814 --no-callees --ready-schedule -j 1 \
  -d "$out" --timeout 2100 --report "$out/integrated-startup-lift.json"
cd "$top/lean"
lake build Showcase.InitialDataBounds Showcase.WasiFrameWrites Showcase.WasiCatArguments
export LEAN_PATH="$out:$top/lean/.lake/build/lib/lean"
for mod in CatInitialMachine CatStartupPrefix CatMainEntryByte CatThreadBootstrap CatMainFirstStep \
           CatArgvFirstStep CatFirstAllocation CatArgvColdIntegration CatArgvWarmIntegration CatArgvBridge \
           CatArgvActualWriteback CatArgvDirectFirst CatArgvExactInitialCalls CatMainArgCopy; do
  lean -j 1 -o "$out/$mod.olean" "$here/$mod.lean" > "$out/$mod-axioms.log"
  cat "$out/$mod-axioms.log"
done
python3 - "$out" <<'PY'
import re
import sys
from pathlib import Path
d = Path(sys.argv[1])
allowed = {"Classical.choice", "Quot.sound", "propext"}
log = (d / "CatArgvColdIntegration-axioms.log").read_text()
for name in ("ready_malloc_size", "ready_malloc_heap_word", "real_arg_allocations"):
    line = re.search(r"^'CatArgvColdIntegration\." + name + r"' depends on axioms: \[([^\]]+)\]$", log, re.M)
    if not line or not set(map(str.strip, line[1].split(","))) <= allowed:
        raise SystemExit("integrated canonical allocation proof gate failed: " + name)
continuation = (d / "CatArgvExactInitialCalls-axioms.log").read_text()
m = re.search(r"^'CatArgvExactInitialCalls\.thunk_reads_frozen_argv' depends on axioms: \[([^\]]+)\]$", continuation, re.M)
if not m or not set(map(str.strip, m[1].split(","))) <= {"Classical.choice", "Quot.sound", "propext"}:
    raise SystemExit("canonical startup argv continuation kernel-only gate failed")
main_copy = (d / "CatMainArgCopy-axioms.log").read_text()
m = re.search(r"^\x27CatMainArgCopy\.main_copies_argv0\x27 depends on axioms: \[([^\]]+)\]$", main_copy, re.M)
if not m or not set(map(str.strip, m[1].split(","))) <= {"Classical.choice", "Quot.sound", "propext"}:
    raise SystemExit("compiled main argv copy kernel-only gate failed")
PY
