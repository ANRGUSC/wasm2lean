#!/bin/bash
# scratch/run.sh MODE ID...: build (errors in build.txt), then trace.py
export PATH=/opt/lean/lean-4.37.1-linux/bin:$HOME/.elan/bin:$PATH
(cd lean && lake build Wasm2Lean Wasm2Lean.Contract.Auto Wasm2Lean.Contract.Check Wasm2Lean.Contract.Refute) > "$ADHOC_OUT/build.txt" 2>&1 || { tail -c 60000 "$ADHOC_OUT/build.txt" > "$ADHOC_OUT/b2.txt"; mv "$ADHOC_OUT/b2.txt" "$ADHOC_OUT/build.txt"; echo "build failed"; exit 1; }
tail -c 300 "$ADHOC_OUT/build.txt" > "$ADHOC_OUT/b2.txt"; mv "$ADHOC_OUT/b2.txt" "$ADHOC_OUT/build.txt"
[ "$1" = check ] && { shift; export W2L_CHECK=1; }
python3 scratch/trace.py "$@"
