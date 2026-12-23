#!/bin/sh
# EXPERIMENTAL: independently check the canonical parser trace proposal.
# "data" checks the finite memory certificate and exact supplemental lifts;
# it does NOT establish that f26 follows that trace.
# "full" additionally checks every lifted continuation and the final theorem.
# Usage: check-parse-matches.sh WASM FRAMES EXISTING_LIFT BUILD_DIRECTORY data|full
set -eu
[ "$#" -eq 5 ] || { echo "usage: $0 WASM FRAMES EXISTING_LIFT BUILD_DIRECTORY data|full" >&2; exit 2; }
mode=$5
case "$mode" in data|full) ;; *) exit 2;; esac
wasm=$(realpath "$1")
frames=$(realpath "$2")
lift=$(realpath "$3")
mkdir -p "$4"
out=$(realpath "$4")
here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
top=$(CDPATH='' cd -- "$here/../.." && pwd)
cd "$top/lean"
lake build Wasm2Lean Showcase.AbstractCalls
export LEAN_PATH="$out:$lift:$top/lean/.lake/build/lib/lean"
python3 "$here/guest_parse_matches_lean.py" "$wasm" "$out" --frames "$frames"
for mod in CatByteTrace CatStartupCopy; do
  lean -j 1 -o "$out/$mod.olean" "$here/$mod.lean"
done
check() {
  echo "Checking $1"
  lean -j 1 -o "$out/$1.olean" "$out/$1.lean"
}
check CatParseMatchesPaths
i=0
while [ -f "$out/CatParseMatchesDataPart$i.lean" ]; do
  check "CatParseMatchesDataPart$i"
  i=$((i+1))
done
[ "$i" -eq 32 ] || { echo >&2 "unexpected data module count"; exit 1; }
check CatParseMatchesData
lifts="62 156 157 166 173 174 175 181 203 226 227 228 247 248 256 303 306 320 323 324 332 334 338 339 342 344 350 353 360 556 801 819"
for f in $lifts; do
  check "CatParseMatchesLift$f"
done
check CatParseMatchesSupport
if [ "$mode" = full ]; then
  i=0
  while [ -f "$out/CatParseMatchesProofPart$i.lean" ]; do
    case "$i" in
      14)
        for k in 0 1 2 3; do check "CatParseMatchesProofPart14Chunk0Piece$k"; done
        for j in 0 1 2 3 4 5 6 7; do check "CatParseMatchesProofPart${i}Chunk$j"; done
        ;;
      16)
        for j in 0 1 2 3 4 5 6 7; do check "CatParseMatchesProofPart${i}Chunk$j"; done
        ;;
    esac
    check "CatParseMatchesProofPart$i"
    i=$((i+1))
  done
  [ "$i" -eq 18 ] || { echo >&2 "unexpected proof module count"; exit 1; }
  check CatParseMatches
fi
{
  if [ "$mode" = full ]; then echo "import CatParseMatches"; fi
  echo "import CatParseMatchesData"
  echo "import CatParseMatchesSupport"
  for f in $lifts; do echo "import CatParseMatchesLift$f"; done
  echo "#print axioms CatParseMatchesData.verified"
  echo "#print axioms CatParseMatchesPaths.preserves_size"
  for name in slot_134 slot_135 slot_141 slot_144 slot_145; do
    echo "#print axioms CatParseMatchesSupport.$name"
  done
  for f in $lifts; do echo "#print axioms CatParseMatchesLift$f.same_body"; done
  if [ "$mode" = full ]; then
    for n in run0 run_model run_stable; do echo "#print axioms CatParseMatches.$n"; done
  fi
} > "$out/CatParseMatchesAudit.lean"
lean -j 1 "$out/CatParseMatchesAudit.lean" > "$out/CatParseMatchesAudit.log"
python3 - "$out" "$mode" "$lifts" <<'PY'
import re
import sys
from pathlib import Path
out, mode, lifts = sys.argv[1:]
log = (Path(out) / "CatParseMatchesAudit.log").read_text()
print(log, end="")
allowed = {"propext", "Classical.choice", "Quot.sound"}
expected = ["CatParseMatchesData.verified", "CatParseMatchesPaths.preserves_size"]
expected += [f"CatParseMatchesLift{f}.same_body" for f in lifts.split()]
expected += [f"CatParseMatchesSupport.slot_{n}" for n in (134, 135, 141, 144, 145)]
if mode == "full":
    expected += [f"CatParseMatches.{n}" for n in ("run0", "run_model", "run_stable")]
for name in expected:
    match = re.search(r"^'" + re.escape(name) + r"' depends on axioms: \[([^\]]*)\]$", log, re.M)
    no_axioms = re.search(r"^'" + re.escape(name) + r"' does not depend on any axioms$", log, re.M)
    if not no_axioms and (not match or not set(filter(None, map(str.strip, match[1].split(",")))) <= allowed):
        raise SystemExit("parser trace kernel-only gate failed: " + name)
print("Checked data and exact lifts only; no f26 execution claim." if mode=="data"
      else "Checked exact f26 execution.")
PY
