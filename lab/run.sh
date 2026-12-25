set -u
cd lean
for f in Machine Term Step Check; do echo "== $f"; lake build Wasm2Lean.Sim.$f 2>&1 | grep -v "^✔\|^ℹ" | head -${N:-260} || true; if ! lake build Wasm2Lean.Sim.$f >/dev/null 2>&1; then break; fi; done
