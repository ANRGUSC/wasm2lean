set -u
cd lean
for f in Machine Term Step Check; do echo "== $f"; lake build Wasm2Lean.Sim.$f 2>&1 | grep -v "^✔\|^ℹ" | head -260 || true; if ! lake build Wasm2Lean.Sim.$f >/dev/null 2>&1; then exit 0; fi; done
for f in ../lab/gen/*.lean; do echo "== $f"; ( time lake env lean "$f" 2>&1 | cut -c1-1500 | head -150 ) 2>&1; done
