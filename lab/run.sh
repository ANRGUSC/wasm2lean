set -u
cd lean
for f in Machine Term Step Check; do echo "== $f"; time lake build Wasm2Lean.Sim.$f 2>&1 | tail -150; done
