#!/bin/sh
# Exact default main and Once-cell prefix with canonical WASI argv services.
set -eu
wasm=$1
mkdir -p "$2"
out=$(CDPATH='' cd -- "$2" && pwd)
here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
top=$(CDPATH='' cd -- "$here/../.." && pwd)
cli=${WASM2LEAN_CLI:-wasm2lean}
digest=316191156f08cebc9c0f3e1046a5e1163a316a17fc9810c0db82f19ee7f95fa0
"$cli" check "$wasm" --expect-input-sha256 "$digest" --keep-custom -n Coreutils \
  --func 97 --func 99 --func 100 --no-callees --ready-schedule -j 1 \
  -d "$out" --timeout 1500 --report "$out/main-arguments-lift.json"
(cd "$top/lean" && lake build Showcase.WasiFrameWrites Showcase.WasiCatArguments)
export LEAN_PATH="$out:$top/lean/.lake/build/lib/lean"
for id in CatMainFirstStep CatArgvBridge; do
  lean -j 1 "$here/$id.lean" > "$out/$id-axioms.log"
  cat "$out/$id-axioms.log"
done
python3 - "$out" <<'PY'
import re
import sys
from pathlib import Path

tags = {
    "CatMainFirstStep": ("argument_once_calls_init_node", "main_enters_initialized_arguments",
                         "argument_once_installs_thunk_result", "main_argv_single_nonempty",
                         "main_after_actual_argv_thunk", "arg_preamble_preserves_heap_word"),
    "CatArgvBridge": ("imported_sizes", "imported_bytes"),
}
for module, names in tags.items():
    log = (Path(sys.argv[1]) / (module + "-axioms.log")).read_text()
    for name in names:
        m = re.search(r"^'" + module + r"\." + name + r"' depends on axioms: \[([^\]]+)\]$", log, re.M)
        if not m or not set(map(str.strip, m[1].split(","))) <= {"Classical.choice", "Quot.sound", "propext"}:
            raise SystemExit("default arguments kernel-only gate failed: " + module + "." + name)
PY
