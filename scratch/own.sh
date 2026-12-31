# own examples through the tests, logs back
export W2L_LOG=$ADHOC_OUT/log.txt W2L_GOALS=1
python3 bench/test_rounds.py "$@" > "$ADHOC_OUT/test.txt" 2>&1; r=$?
tail -c 300000 "$ADHOC_OUT/log.txt" | cut -c1-3000 > "$ADHOC_OUT/log2.txt"; rm "$ADHOC_OUT/log.txt"
cut -c1-400 "$ADHOC_OUT/test.txt" | grep -a "^Years\|^Tank\|^Ran\|^OK\|^FAILED\|error" | head -40; exit $r
