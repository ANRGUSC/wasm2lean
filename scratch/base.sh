# the example set in the normal order of routes: rows only
python3 bench/test_rounds.py "$@" > /tmp/t.txt 2>&1
grep -a "^row\|^Ran" /tmp/t.txt | cut -c1-420 > "$ADHOC_OUT/rows.txt"
