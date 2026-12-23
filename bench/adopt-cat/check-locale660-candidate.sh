#!/bin/sh
# Experimental certificate only. This is deliberately not a release gate.
# LEAN_PATH must contain the exact scoped Coreutils lift and the checked
# CatGrowingTrace / CatGrowingCheckpoint dependencies.
set -eu
[ $# -ge 1 ] && [ $# -le 2 ] || {
  echo "usage: $0 GENERATED_DIRECTORY [samples|all]" >&2; exit 2;
}
out=$(CDPATH='' cd -- "$1" && pwd)
mode=${2:-samples}
case "$mode" in samples|all) ;; *) exit 2;; esac
cd "$out"
export LEAN_PATH="$out${LEAN_PATH:+:$LEAN_PATH}"
check() {
  mod=$1
  echo "Checking $mod"
  # Always recheck, rather than accepting stale files from another candidate.
  lean -j 1 -o "$mod.olean" "$mod.lean" >"$mod.log" 2>&1 || {
    cat "$mod.log" >&2; exit 1;
  }
}
for p in $(printf '%s\n' CatLocale660Lift*.lean | sort -V); do check "${p%.lean}"; done
for p in $(printf '%s\n' CatLocale660PathsPart*.lean | sort -V); do check "${p%.lean}"; done
check CatLocale660Paths
check CatLocale660Support
if [ "$mode" = all ]; then
  for p in $(printf '%s\n' CatLocale660DataPart*.lean | sort -V); do check "${p%.lean}"; done
  check CatLocale660Data
  for p in $(printf '%s\n' CatLocale660ProofPart*.lean | sort -V); do check "${p%.lean}"; done
  check CatLocale660
  cat CatLocale660.log
  python3 - <<'PY'
from pathlib import Path
import re
s=Path('CatLocale660.log').read_text()
allowed={'propext','Classical.choice','Quot.sound'}
for th in ('run0','run_model','run_stable'):
    m=re.search(r"^'CatLocale660\."+th+r"' depends on axioms: \[([^\]]*)\]$",s,re.M)
    if not m or not set(map(str.strip,m[1].split(','))) <= allowed:
        raise SystemExit('axiom audit failed: '+th)
PY
else
  # A reproducible sample from the canonical trace, not the whole proof:
  # six tail calls (including f646 hashing and f708) and one early
  # raw-check/compaction boundary.
  python3 - <<'PY'
from pathlib import Path
import re
s=Path('CatLocale660ProofPart0.lean').read_text()
a=s.index('theorem run1478 ')
b=s.index('\ntheorem ',a+1)
Path('CatLocale660ExecutionSample.lean').write_text(s[:b]+'\n#print axioms run1478\nend CatLocale660ProofPart0\n')
s='''import CatLocale660Paths
import CatGrowingCheckpoint
open Wasm2Lean CatGrowingTrace CatLocale660Paths
namespace CatLocale660DataSample
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
noncomputable section
'''
for i in range(3):
    for line in Path(f'CatLocale660DataPart{i}.lean').read_text().splitlines():
        m=re.match(r'def state(\d+)',line)
        if m and int(m[1])<=67:
            s+=line+'\n'
        if line.startswith(('theorem v0s0o0_4 ', 'theorem v1s0o0_2 ', 'theorem v35s194raw ', 'theorem v35s194 ')):
            s+=line+'\n'
s+='#print axioms v35s194\n#print axioms v1s0o0_2\nend\nend CatLocale660DataSample\n'
Path('CatLocale660DataSample.lean').write_text(s)
PY
  check CatLocale660ExecutionSample
  check CatLocale660DataSample
  cat CatLocale660ExecutionSample.log CatLocale660DataSample.log
  python3 - <<'PY'
from pathlib import Path
import re
s=Path('CatLocale660ExecutionSample.log').read_text()
m=re.search(r"^'CatLocale660ProofPart0\.run1478' depends on axioms: \[([^\]]+)\]$",s,re.M)
if not m or not set(map(str.strip,m[1].split(','))) <= {'propext','Classical.choice','Quot.sound'}:
    raise SystemExit('execution sample axiom audit failed')
s=Path('CatLocale660DataSample.log').read_text()
for th in ('v35s194','v1s0o0_2'):
    if f"'CatLocale660DataSample.{th}' does not depend on any axioms" not in s:
        raise SystemExit('data sample axiom audit failed: '+th)
PY
  echo 'Sample checks passed. Full f660 execution is NOT established.'
fi
