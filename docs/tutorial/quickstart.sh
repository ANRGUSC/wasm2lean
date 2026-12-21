#!/bin/sh
# Requires an installed wasm2lean and a completed "wasm2lean setup".
set -eu
here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
work=$(mktemp -d)
printf 'Checking the example in %s\n' "$work"
cd "$work"
python3 - <<'PY'
from pathlib import Path
# (module (func (export "answer") (result i32) i32.const 42))
Path("example.wasm").write_bytes(bytes.fromhex(
    "0061736d01000000 0105016000017f 03020100 070a0106616e737765720000 0a06010400412a0b"))
PY
wasm2lean check example.wasm --keep-custom -d cert --report lift.json
wasm2lean lean "$here/Answer.lean" -d cert --require-kernel Answer.returns42
python3 - <<'PY'
import json
from pathlib import Path
lift = json.loads(Path("lift.json").read_text())
if (not lift["check"]["certified"] or lift["exports"] != {"answer": 0}
        or lift["check"]["scope"] != "module" or lift["stripped_custom"]):
    raise SystemExit("Unexpected certificate scope")
print("Verified Answer.returns42 for", lift["input_identity"]["raw_sha256"])
print("Inspect the proof and report in", Path.cwd())
PY
