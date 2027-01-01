# own examples through the tests, logs back.  First argument: mode of the loops ("" or rounds)
bash scratch/build.sh || exit 1
export W2L_GOALS=1 W2L_LOG=$ADHOC_OUT/log.txt
[ "$1" != std ] && export W2L_LOOPS=$1; shift
python3 bench/test_rounds.py "$@" > "$ADHOC_OUT/test.txt" 2>&1; r=$?
tail -c 400000 "$ADHOC_OUT/log.txt" | cut -c1-3000 > "$ADHOC_OUT/log2.txt"; rm "$ADHOC_OUT/log.txt"
exit $r
