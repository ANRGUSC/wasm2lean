#!/bin/sh
# Exact selected CRT startup and conditional root return, not full applet execution.
set -eu
wasm=$1
mkdir -p "$2"
out=$(CDPATH='' cd -- "$2" && pwd)
here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
top=$(CDPATH='' cd -- "$here/../.." && pwd)
cli=${WASM2LEAN_CLI:-wasm2lean}
digest=316191156f08cebc9c0f3e1046a5e1163a316a17fc9810c0db82f19ee7f95fa0
"$cli" check "$wasm" --expect-input-sha256 "$digest" --keep-custom -n Coreutils \
  --func 14 --func 16 --func 126 --func 794 --func 798 --func 799 --no-callees --ready-schedule -j 1 \
  -d "$out" --timeout 1500 --report "$out/crt-lift.json"
cd "$top/lean"
lake build Showcase.InitialDataBounds Showcase.WasiFrameWrites Showcase.WasiCatArguments
export LEAN_PATH="$out:$top/lean/.lake/build/lib/lean"
for id in CatInitialMachine CatStartupPrefix CatMainEntryByte CatThreadBootstrap; do
  lean -j 1 -o "$out/$id.olean" "$here/$id.lean" > "$out/$id-axioms.log"
  cat "$out/$id-axioms.log"
done
python3 - "$out" <<'PY'
import re
import sys
from pathlib import Path

out = Path(sys.argv[1])
allowed = {"Classical.choice", "Quot.sound", "propext"}
required = {
    "CatInitialMachine": ["guard_zero", "initial_stdin_fields", "allocator_first_words_zero"],
    "CatStartupPrefix": ["initialise", "constructors", "from_initial_memory"],
    "CatThreadBootstrap": ["first_thread", "first_thread_from_initial", "destructors",
                           "main_preserves_heap_word", "allocator_first_words_before_trampoline",
                           "initialized_allocator_word_before_trampoline",
                           "first_thread_main_return", "exact_root_conditional_main",
                           "first_thread_default_shutdown", "exact_root_conditional_default_shutdown",
                           "main_flag_before_trampoline", "ctor_slot_before_trampoline"],
    "CatMainEntryByte": ["flag_zero", "ctor_slot_word", "ctor_table_lookup", "ctor_signature", "dispatch_argv_thunk"],
}
for ns, names in required.items():
    log = (out / (ns + "-axioms.log")).read_text()
    for name in names:
        m = re.search(r"^'" + ns + r"\." + name + r"' depends on axioms: \[([^\]]+)\]$", log, re.M)
        if not m or not set(map(str.strip, m[1].split(","))) <= allowed:
            raise SystemExit("canonical CRT kernel-only gate failed: " + ns + "." + name)
PY
