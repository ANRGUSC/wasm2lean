#!/bin/sh
# Run against the packaged public CLI and the exact pre-frozen coreutils binary.
# This certifies the guest WASI wrappers and the linked POSIX shims, not the behavior of cat's _start.
set -eu
wasm=$1
out=$2
here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
cli=${WASM2LEAN_CLI:-wasm2lean}
case ${3:-local} in
  local) digest=ec74b62f4761012d8d2b55393454eea8a93411553f2d95eedda3f576168dec08 ;;
  normalized) digest=316191156f08cebc9c0f3e1046a5e1163a316a17fc9810c0db82f19ee7f95fa0 ;;
  *) printf '%s\n' "usage: check-wrappers.sh WASM OUTPUT [local|normalized]" >&2; exit 2 ;;
esac
mkdir -p "$out"
"$cli" check "$wasm" --expect-input-sha256 "$digest" --keep-custom -n Coreutils \
  --func read --func write --func __wasi_fd_read --func __wasi_fd_write -d "$out" --timeout 1800 \
  --ready-schedule -j 2 --profile "$out/profile.json" --report "$out/wrappers.json"
"$cli" lean "$here/CatWrappers.lean" -d "$out" --timeout 300 > "$out/wrappers.axioms.log"
cat "$out/wrappers.axioms.log"
python3 - "$out" <<'PY'
import json
from pathlib import Path
import sys

p = Path(sys.argv[1])
r = json.loads((p / "wrappers.json").read_text())
assert r["check"]["certified"] and r["check"]["scope"] == [767, 768, 777, 778]
assert r["input_identity"]["raw_sha256"] == r["input_identity"]["certified_bytes_sha256"]
log = (p / "wrappers.axioms.log").read_text().splitlines()
facts = ("import_read", "import_write", "read_normal", "write_normal", "read_trap", "write_trap", "read_cannot_preserve_trace")
for fact in facts:
    assert any(line.startswith("CatWrappers." + fact + ": proved, kernel only") for line in log), fact
for fact in ("read_transfer", "write_transfer"):
    assert any(line.startswith("CatPosix." + fact + ": proved, kernel only") for line in log), fact
PY
