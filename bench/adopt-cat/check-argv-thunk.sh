#!/bin/sh
# Exact compiled argv0 thunk entry; no claim of completed Rust vector creation.
set -eu
wasm=$1
mkdir -p "$2"
out=$(CDPATH='' cd -- "$2" && pwd)
here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
top=$(CDPATH='' cd -- "$here/../.." && pwd)
cli=${WASM2LEAN_CLI:-wasm2lean}
digest=316191156f08cebc9c0f3e1046a5e1163a316a17fc9810c0db82f19ee7f95fa0
"$cli" check "$wasm" --expect-input-sha256 "$digest" --keep-custom -n Coreutils \
  --func 658 --no-callees --ready-schedule -j 1 \
  -d "$out" --timeout 1500 --report "$out/argv-thunk-lift.json"
(cd "$top/lean" && lake build Showcase.WasiFrameWrites Showcase.WasiCatArguments)
export LEAN_PATH="$out:$top/lean/.lake/build/lib/lean"
{
  lean -j 1 "$here/CatArgvFirstStep.lean"
  lean -j 1 "$here/CatArgvDirectFirst.lean"
  lean -j 1 "$here/CatArgvCleanup.lean"
  lean -j 1 "$here/CatArgvReturnTail.lean"
} > "$out/argv-thunk-axioms.log"
cat "$out/argv-thunk-axioms.log"
python3 - "$out/argv-thunk-axioms.log" <<'PY'
from pathlib import Path
import re
import sys
log = Path(sys.argv[1]).read_text()
for name in ("reaches_vector_allocation", "argument_size_writes_preserve_heap_word",
             "one_item_vector_header", "copy_single_argument", "installs_single_string"):
    match = re.search(r"^'CatArgvFirstStep\." + name + r"'" depends on axioms: \[([^\]]+)\]$", log, re.M)
    if not match or not set(map(str.strip, match[1].split(","))) <= {"Classical.choice", "Quot.sound", "propext"}:
        raise SystemExit("argv thunk kernel-only gate failed")
checks = {"CatArgvDirectFirst": ("allocator_return_continues", "second_return_and_argument_bytes"),
          "CatArgvCleanup": ("releases_temporary_argv", "live_string_selects_return_vector",
                             "return_vector_requests_48"),
          "CatArgvReturnTail": ("return_allocation_success", "one_item_return_stores",
                               "drops_prior_vec_and_returns")}
for module, names in checks.items():
    for name in names:
        match = re.search(r"^\x27" + module + r"\." + name + r"\x27 depends on axioms: \[([^\]]+)\]$", log, re.M)
        if not match or not set(map(str.strip, match[1].split(","))) <= {"Classical.choice", "Quot.sound", "propext"}:
            raise SystemExit("argv continuation kernel-only gate failed: " + name)
PY
