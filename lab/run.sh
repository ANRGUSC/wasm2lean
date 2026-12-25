set -u
cd lean
flt() { awk '/^error/{p=1;n=0} /^warning|^trace|^info/{p=0} p&&n<34{n++; print substr($0,1,400)}'; }
for f in Machine Term Step Check; do echo "== $f"; lake build Wasm2Lean.Sim.$f > /tmp/o 2>&1; r=$?; flt < /tmp/o | head -500
 if [ $r != 0 ]; then for g in Step Check; do [ $g = $f ] && continue; done
  # look at later files with the errors admitted: only while working
  LEAN_PATH=.lake/build/lib/lean lake env lean -o .lake/build/lib/lean/Wasm2Lean/Sim/$f.olean Wasm2Lean/Sim/$f.lean >/dev/null 2>&1; echo "partial $f"; for g in Step Check; do case $f$g in StepStep|CheckCheck|CheckStep) continue;; esac; echo "== partial $g"; lake env lean -o .lake/build/lib/lean/Wasm2Lean/Sim/$g.olean Wasm2Lean/Sim/$g.lean 2>&1 | sed 's/^[^ ]*: error/error: &/' | flt | head -400; done; exit 0; fi; done
for f in ../lab/gen/*.lean; do echo "== $f"; ( time lake env lean "$f" 2>&1 | cut -c1-1500 | head -150 ) 2>&1; done
