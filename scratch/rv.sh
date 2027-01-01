python3 scratch/rv.py "$@" > "$ADHOC_OUT/all.txt" 2>&1; grep -a "^row" "$ADHOC_OUT/all.txt" > "$ADHOC_OUT/rows.txt"; cat "$ADHOC_OUT/rows.txt"
