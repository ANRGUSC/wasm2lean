set -u
cd lean
flt() { awk '/^error/{p=1;n=0} /^warning|^trace|^info/{p=0} p&&n<34{n++; print substr($0,1,400)}'; }
for f in Machine Term Step Check; do echo "== $f"; lake build Wasm2Lean.Sim.$f > /tmp/o 2>&1; r=$?; flt < /tmp/o | head -500
 if [ $r != 0 ]; then
  # working aid: admit the broken proofs of this file to see the errors of the next one
  if [ $f != Check ]; then python3 ../lab/admit.py Wasm2Lean/Sim/$f.lean; lake build Wasm2Lean.Sim.$f > /tmp/o 2>&1 || { flt < /tmp/o | head -20; exit 0; }; echo "(admitted $f)"; bad=1; else exit 0; fi; fi; done
[ -z "${bad:-}" ] || exit 0
for f in ../lab/gen/*.lean; do echo "== $f"; ( time lake env lean "$f" 2>&1 | cut -c1-1500 | head -150 ) 2>&1; done
