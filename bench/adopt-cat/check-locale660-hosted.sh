#!/bin/sh
# Fresh exact-input replay. No whole guest verdict until the last
# composed theorem and independent checker succeed.
set -eu
[ "$#" -eq 2 ] || { echo "usage: $0 WASM NEW_WORK_DIRECTORY" >&2; exit 2; }
wasm=$(realpath "$1")
[ ! -e "$2" ] || { echo "use a fresh work directory" >&2; exit 2; }
mkdir -p "$2"
work=$(realpath "$2")
here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
root=$(CDPATH='' cd -- "$here/../.." && pwd)
cd "$root"
export ELAN_TOOLCHAIN="$(cat lean/lean-toolchain)"
export WASM2LEAN_LEAN_DIR="$root/lean"
(cd lean && lake build Wasm2Lean Showcase.InitialDataBounds Showcase.WasiFrameWrites \
  Showcase.WasiCatArguments Showcase.WasiCopyStep Showcase.AbstractCalls)
python3 - "$wasm" "$work/lift" <<'PY'
import json, subprocess, sys
from pathlib import Path
sys.path.insert(0, 'bench/adopt-cat')
import replay
wasm, out = map(Path, sys.argv[1:])
out.mkdir()
cmd = [sys.executable, '-m', 'wasm2lean', 'check', str(wasm),
       '--expect-input-sha256', replay.DIGEST, '--keep-custom', '-n', 'Coreutils',
       '--no-callees', '--ready-schedule', '-j', '2', '-d', str(out),
       '--timeout', '2400', '--report', str(out/'lift.json')]
for f in replay.SCOPE: cmd += ['--func', str(f)]
subprocess.run(cmd, check=True)
lift = json.loads((out/'lift.json').read_text())
replay.verify_lift(lift)
prefix = replay.compile_sections(out, wasm)
(out/'prefix.json').write_text(json.dumps(prefix, indent=2)+'\n')
PY
export LEAN_PATH="$work/lift:$root/lean/.lake/build/lib/lean"
python3 "$here/guest_locale660_lean.py" "$wasm" "$work/candidate"
sh "$here/check-locale660-candidate.sh" "$work/candidate" all

# The generated component and all downstream proofs share the same checked
# Coreutils environment. Build the exact final model projection and theorem.
python3 "$here/guest_locale660_projection.py" "$work/candidate"
cp "$here/final-cat.lean.in" "$work/candidate/CatCanonicalCat.lean"
export LEAN_PATH="$work/candidate:$work/lift:$root/lean/.lake/build/lib/lean"
for mod in CatLocale660FinalProjection CatCanonicalCat; do
  (cd "$work/candidate" && lean -j 1 -o "$mod.olean" "$mod.lean" > "$mod.log" 2>&1) || {
    cat "$work/candidate/$mod.log" >&2; exit 1;
  }
done
cat "$work/candidate/CatCanonicalCat.log"
# Nanoda uses a single module search directory. Link only the checked
# candidate modules; any colliding module name fails the link step.
for f in "$work/candidate/"*.olean; do ln -s "$f" "$work/lift/"; done
python3 - "$work" "$wasm" <<'PYFINAL'
import hashlib, json, re, subprocess, sys
from pathlib import Path
sys.path.insert(0, 'bench/adopt-cat')
import replay
work, wasm = map(Path, sys.argv[1:])
candidate = work/'candidate'
log = (candidate/'CatCanonicalCat.log').read_text()
result = replay.audit(log, ['CatCanonicalCat'])['CatCanonicalCat']
axioms = re.search(r"^'CatCanonicalCat\.io' depends on axioms: \[([^\]]*)\]$", log, re.M)
if not axioms or not set(map(str.strip, axioms[1].split(','))) <= replay.STD_AXIOMS:
    raise SystemExit('final theorem axiom audit failed')
digest = hashlib.sha256(wasm.read_bytes()).hexdigest()
if digest != replay.DIGEST:
    raise SystemExit('canonical digest changed')
receipt = dict(revision=subprocess.check_output(['git','rev-parse','HEAD'],text=True).strip(),
               raw_sha256=digest, theorem='CatCanonicalCat.io',
               source_sha256=hashlib.sha256((candidate/'CatCanonicalCat.lean').read_bytes()).hexdigest(),
               kernel=result, kernel_whole_guest_proved=True, whole_guest_proved=False)
(candidate/'final-kernel.json').write_text(json.dumps(receipt, indent=2)+'\n')
count = result['theorems']
subprocess.run([sys.executable,'bench/nanoda.py','CatCanonicalCat','--build-dir',str(work/'lift'),
                '--threads','1','--name',str(candidate),'--namespace-count',f'CatCanonicalCat={count}'], check=True)
rows = json.loads((candidate/'nanoda.json').read_text())
if not (isinstance(rows,list) and len(rows)==1 and rows[0].get('module')=='CatCanonicalCat'
        and rows[0].get('ok') is True and rows[0].get('rc')==0
        and rows[0].get('namespace_theorems')=={'CatCanonicalCat':count}
        and type(rows[0].get('declarations')) is int and rows[0]['declarations']>=count):
    raise SystemExit('independent final theorem replay did not pass')
receipt.update(whole_guest_proved=True,nanoda=rows)
(candidate/'final-receipt.json').write_text(json.dumps(receipt,indent=2)+'\n')
print('Exact canonical default cat theorem and independent replay passed.')
PYFINAL
