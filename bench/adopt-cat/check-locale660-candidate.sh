#!/bin/sh
# Experimental certificate only. This is deliberately not a release gate.
# LEAN_PATH must contain the exact scoped Coreutils lift and the checked
# CatGrowingTrace / CatGrowingCheckpoint / CatCopyChunks dependencies.
set -eu
[ $# -ge 1 ] && [ $# -le 2 ] || {
  echo "usage: $0 GENERATED_DIRECTORY [samples|all]" >&2; exit 2;
}
scripts=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
out=$(CDPATH='' cd -- "$1" && pwd)
mode=${2:-samples}
case "$mode" in samples|all) ;; *) exit 2;; esac
cd "$out"
export LEAN_PATH="$out${LEAN_PATH:+:$LEAN_PATH}"
# Validate all physical Data modules up front. A split candidate must
# supply its exact generated dependency order; legacy unsplit is accepted.
python3 "$scripts/guest_locale660_data_order.py" "$out" > validated-data-order.txt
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
if [ "$mode" = all ]; then
  python3 "$scripts/guest_locale660_untouched.py" "$out"
  check CatLocale660TailUntouched
  cat CatLocale660TailUntouched.log
  python3 - <<'PYFRAME'
from pathlib import Path
import re
s=Path('CatLocale660TailUntouched.log').read_text()
allowed={'propext','Classical.choice','Quot.sound'}
for th in ('verified','preserve'):
    m=re.search(r"^'CatLocale660TailUntouched\."+th+r"' depends on axioms: \[([^\]]*)\]$",s,re.M)
    if not m or not set(map(str.strip,m[1].split(','))) <= allowed:
        raise SystemExit('untouched-path axiom audit failed: '+th)
PYFRAME
fi
check CatLocale660Support
if [ "$mode" = all ]; then
  # First independently audit the semantic execution theorem, which still
  # has an explicit Path.Valid premise. Do not report a full proof until
  # every finite-memory premise and the final theorem have also checked.
  for p in $(printf '%s\n' CatLocale660ProofPart*.lean | sort -V); do
    last=${p%.lean}
    check "$last"
  done
  printf 'import %s\n#check %s.run0\n#print axioms %s.run0\n' "$last" "$last" "$last" >CatLocale660ExecutionAudit.lean
  check CatLocale660ExecutionAudit
  cat CatLocale660ExecutionAudit.log
  python3 - "$last" <<'PYEXEC'
from pathlib import Path
import re
import sys
s=Path('CatLocale660ExecutionAudit.log').read_text()
allowed={'propext','Classical.choice','Quot.sound'}
m=re.search(r"^'"+re.escape(sys.argv[1])+r"\.run0' depends on axioms: \[([^\]]*)\]$",s,re.M)
if not m or not set(map(str.strip,m[1].split(','))) <= allowed:
    raise SystemExit('independent execution axiom audit failed')
PYEXEC
  echo 'Conditional execution checked; finite memory validity still required.'
  # The last exact data checkpoint uses the shared complete sparse-source
  # representation. Generate/validate that representation before Data.
  python3 "$scripts/guest_locale660_projection.py" "$out"
  while read -r p; do check "$p"; done < locale660-projection-modules.txt
  # All compiled call semantics and the sparse projection now compose; the
  # remaining exact finite-memory proof is explicitly a theorem premise.
  cp "$scripts/final-data-bridge.lean.in" CatLocale660DataBridge.lean
  check CatLocale660DataBridge
  cat CatLocale660DataBridge.log
  python3 - <<'PYBRIDGE'
from pathlib import Path
import re
s = Path('CatLocale660DataBridge.log').read_text()
allowed = {'propext','Classical.choice','Quot.sound'}
for theorem in ('io','withData'):
    m = re.search(r"^'CatLocale660DataBridge\."+theorem+r"' depends on axioms: \[([^\]]*)\]$", s, re.M)
    if not m or not set(map(str.strip,m[1].split(','))) <= allowed:
        raise SystemExit('finite data bridge axiom audit failed: '+theorem)
PYBRIDGE
  echo 'Exact guest composition checked conditional on the finite Data certificate.'
  # Revalidate after the projection generator rewrites the final state.
  python3 "$scripts/guest_locale660_data_order.py" "$out" > validated-data-order.txt
  while read -r p; do check "$p"; done < validated-data-order.txt
  check CatLocale660Data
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
  # the complete first execution shard (including f646 hashing and f708)
  # and one early raw-check/compaction boundary.
  python3 - <<'PY'
from pathlib import Path
import re
s=Path('CatLocale660ProofPart0.lean').read_text()
runs=re.findall(r'^theorem (run\d+) ',s,re.M)
assert len(runs)==30
Path('CatLocale660ExecutionSample.lean').write_text('import CatLocale660ProofPart0\n'+''.join(f'#print axioms CatLocale660ProofPart0.{r}\n' for r in runs))
s='''import CatLocale660Paths
import CatGrowingCheckpoint
open Wasm2Lean CatGrowingTrace CatLocale660Paths
namespace CatLocale660DataSample
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
noncomputable section
'''
for mod in Path('validated-data-order.txt').read_text().splitlines():
    if not re.fullmatch(r'CatLocale660DataPart[012](?:Sub[0-9]+)?', mod):
        continue
    for line in Path(mod + '.lean').read_text().splitlines():
        m=re.match(r'def state(\d+)',line)
        if m and int(m[1])<=67:
            s+=line+'\n'
        if line.startswith(('theorem v0s0o0_4 ', 'theorem v1s0o0_2 ', 'theorem v35s194raw ', 'theorem v35s194 ')):
            s+=line+'\n'
s+='#print axioms v35s194\n#print axioms v1s0o0_2\nend\nend CatLocale660DataSample\n'
Path('CatLocale660DataSample.lean').write_text(s)
PY
  while read -r p; do
    case "$p" in
      CatLocale660DataPart0|CatLocale660DataPart0Sub*|CatLocale660DataPart1|CatLocale660DataPart1Sub*) check "$p" ;;
    esac
  done < validated-data-order.txt
  printf 'import CatLocale660DataPart1\n#print axioms CatLocale660DataPart1.v20s2o1_2\n' >CatLocale660CopySample.lean
  check CatLocale660CopySample
  check CatLocale660ProofPart0
  check CatLocale660ExecutionSample
  check CatLocale660DataSample
  cat CatLocale660ExecutionSample.log CatLocale660DataSample.log CatLocale660CopySample.log
  python3 - <<'PY'
from pathlib import Path
import re
s=Path('CatLocale660ExecutionSample.log').read_text()
matches=re.findall(r"^'CatLocale660ProofPart0\.run\d+' depends on axioms: \[([^\]]+)\]$",s,re.M)
if len(matches)!=30 or any(not set(map(str.strip,m.split(','))) <= {'propext','Classical.choice','Quot.sound'} for m in matches):
    raise SystemExit('execution sample axiom audit failed')
s=Path('CatLocale660CopySample.log').read_text()
m=re.search(r"^'CatLocale660DataPart1\.v20s2o1_2' depends on axioms: \[([^\]]+)\]$",s,re.M)
if not m or not set(map(str.strip,m[1].split(','))) <= {'propext','Classical.choice','Quot.sound'}:
    raise SystemExit('bulk copy sample axiom audit failed')
s=Path('CatLocale660DataSample.log').read_text()
for th in ('v35s194','v1s0o0_2'):
    if f"'CatLocale660DataSample.{th}' does not depend on any axioms" not in s:
        raise SystemExit('data sample axiom audit failed: '+th)
PY
  echo 'Sample checks passed. Full f660 execution is NOT established.'
fi
