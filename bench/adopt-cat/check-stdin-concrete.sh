#!/bin/sh
# Run after check-stdin.sh using the checked-out source and pinned Lean.
set -eu
out=$(CDPATH='' cd -- "$1" && pwd)
here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
top=$(CDPATH='' cd -- "$here/../.." && pwd)
python3 - "$out" <<'PY'
import json
from pathlib import Path
import sys

r = json.loads((Path(sys.argv[1]) / "stdin-lift.json").read_text())
h = "316191156f08cebc9c0f3e1046a5e1163a316a17fc9810c0db82f19ee7f95fa0"
if not r["check"]["certified"] or r["check"]["scope"] != [17, 47, 767, 768, 777, 778]:
    raise SystemExit("missing canonical scoped kernel certificate")
if any(r["input_identity"][x] != h for x in ("raw_sha256", "certified_bytes_sha256")):
    raise SystemExit("certificate input is not the normalized uutils Wasm")
PY
cd "$top/lean"
lake build Showcase.WasiCopyStep Showcase.WasiFrameWrites
export LEAN_PATH="$out:$top/lean/.lake/build/lib/lean"
for f in CatWrappers CatLoop CatStdinLoop CatStdinConcrete CatStdinDrain; do
  cp "$here/$f.lean" "$out/$f.lean"
  (
    cd "$out"
    if ! lean -o "$f.olean" "$f.lean" > "$f-axioms.log" 2>&1; then
      cat "$f-axioms.log" >&2
      exit 1
    fi
    cat "$f-axioms.log"
  )
done
python3 - "$out" <<'PY'
from pathlib import Path
import re
import sys

p = Path(sys.argv[1])
s = (p / "CatStdinConcrete-axioms.log").read_text() + (p / "CatStdinDrain-axioms.log").read_text()
required = ("stdin_read_from_modeled_fd", "result_fields", "copied_prefix_at_write",
            "stdout_write_from_modeled_fd", "actual_iteration", "actual_eof",
            "next_ready", "drains_to_actual_outer_eof", "quiet_frame_byte_after_read",
            "quiet_frame_byte_after_write", "outer_exhausted_to_cleanup", "outer_done_to_cleanup", "drains_to_cleanup",
            "drains_from_buffer_initialization", "cleanup_return_zero_given_drop", "ready_stdout_preheader",
            "drop_preserves_byte", "drop_preserves_long", "drop_preserves_size",
            "drainTrace_length", "drain_preserves_word", "drains_with_exact_trace",
            "exhausts_without_eof_budget", "drop_preserves_word", "preheader_to_cleanup",
            "preheader_returns_zero_given_drop")
for name in required:
    m = re.search(r"^'CatStdin(?:Concrete|Drain)\." + name + r"' depends on axioms: \[([^\]]+)\]$", s, re.M)
    if not m or not set(map(str.strip, m[1].split(","))) <= {"Classical.choice", "Quot.sound", "propext"}:
        raise SystemExit("exact guest kernel-only gate failed: " + name)
PY
