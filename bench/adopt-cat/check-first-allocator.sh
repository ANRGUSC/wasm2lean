#!/bin/sh
# Exact cold prefix of the canonical compiled allocator.
set -eu
wasm=$1
mkdir -p "$2"
out=$(CDPATH='' cd -- "$2" && pwd)
here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
top=$(CDPATH='' cd -- "$here/../.." && pwd)
cli=${WASM2LEAN_CLI:-wasm2lean}
digest=316191156f08cebc9c0f3e1046a5e1163a316a17fc9810c0db82f19ee7f95fa0
"$cli" check "$wasm" --expect-input-sha256 "$digest" --keep-custom -n Coreutils \
  --func 813 --func 814 --no-callees --ready-schedule -j 1 \
  -d "$out" --timeout 1500 --report "$out/first-allocator-lift.json"
(cd "$top/lean" && lake build Showcase.WasiFrameWrites Showcase.WasiCatArguments)
export LEAN_PATH="$out:$top/lean/.lake/build/lib/lean"
for mod in CatFirstAllocation CatArgvWarmIntegration CatArgvStringAllocation \
           CatArgvBridge CatArgvActualWriteback CatArgvFinishMemory CatArgvReleaseMemory CatArgvReturnAllocate CatMainArgAllocate; do
  lean -j 1 -o "$out/$mod.olean" "$here/$mod.lean" > "$out/$mod-axioms.log"
  cat "$out/$mod-axioms.log"
done
python3 - "$out" <<'PY'
from pathlib import Path
import re
import sys
d = Path(sys.argv[1])
log = (d / "CatFirstAllocation-axioms.log").read_text()
for case in ("cold_prefix", "initializes_eight_bin_batches", "cold_setup_from_four_byte_request",
             "installs_actual_top_chunk", "top_split_returns_first", "initialized_bitmap_words",
             "cold_segment_limit", "initialized_topsize", "first_malloc_returns_actual_pointer",
             "warm_top_split_16", "second_malloc_returns_actual_pointer",
             "warm_top_split_16_at_stack", "warm_malloc_with_room"):
    m = re.search(r"^'CatFirstAllocation\." + case + r"' depends on axioms: \[([^\]]+)\]$", log, re.M)
    if not m or not set(map(str.strip, m[1].split(","))) <= {"Classical.choice", "Quot.sound", "propext"}:
        raise SystemExit("first allocator kernel-only gate failed: " + case)
for mod, name in (("CatArgvWarmIntegration", "allocates_actual_vector_slot"),
                  ("CatArgvStringAllocation", "allocates_actual_string_buffer")):
    log = (d / (mod + "-axioms.log")).read_text()
    m = re.search(r"^'" + mod + r"\." + name + r"' depends on axioms: \[([^\]]+)\]$", log, re.M)
    if not m or not set(map(str.strip, m[1].split(","))) <= {"Classical.choice", "Quot.sound", "propext"}:
        raise SystemExit("warm argv kernel-only gate failed: " + name)
extras = {
    "CatMainArgAllocate": ("smallbin_return_to_main_body", "smallbin_return_to_main"),
    "CatArgvReturnAllocate": ("warm_top_split_return_vector_at_stack", "allocates_actual_return_vector"),
    "CatArgvActualWriteback": ("write_actual_argv_bytes",),
    "CatArgvStringAllocation": ("read_after_copy_away", "word_after_copy_away", "copied_payload_byte"),
    "CatArgvReleaseMemory": ("before_free_chunk_headers", "before_free_initial_bitmap",
                             "before_free_allocator_bottom"),
    "CatArgvFinishMemory": ("before_free_has_actual_string", "before_free_preserves_heap_word"),
}
for mod, names in extras.items():
    log = (d / (mod + "-axioms.log")).read_text()
    for name in names:
        m = re.search(r"^'" + mod + r"\." + name + r"' depends on axioms: \[([^\]]+)\]$", log, re.M)
        if not m or not set(map(str.strip, m[1].split(","))) <= {"Classical.choice", "Quot.sound", "propext"}:
            raise SystemExit("canonical bytes or frame gate failed: " + name)
PY
