# own examples through the tests, logs back.  First argument: mode of the loops ("" or rounds)
(cd lean; lake build Wasm2Lean Wasm2Lean.Contract.Auto Wasm2Lean.Contract.Check Wasm2Lean.Contract.Refute) > /tmp/build.txt 2>&1 || { grep -A8 "^error" /tmp/build.txt | cut -c1-600 | head -200 > "$ADHOC_OUT/errors.txt"; exit 1; }
export W2L_LOG=$ADHOC_OUT/log.txt W2L_GOALS=1
[ -n "$1" ] && export W2L_LOOPS=$1; shift
python3 bench/test_rounds.py "$@" > "$ADHOC_OUT/test.txt" 2>&1; r=$?
tail -c 300000 "$ADHOC_OUT/log.txt" | cut -c1-3000 > "$ADHOC_OUT/log2.txt"; rm "$ADHOC_OUT/log.txt"
cut -c1-400 "$ADHOC_OUT/test.txt" | grep -a "^Years\|^Tank\|^Ticks\|^Ran\|^OK\|^FAILED\|error" | head -40; exit $r
