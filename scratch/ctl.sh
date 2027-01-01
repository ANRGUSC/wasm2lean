python3 scratch/ctl.py "$@" > /tmp/c.txt 2>&1; grep -a "^ctl" /tmp/c.txt > "$ADHOC_OUT/ctl.txt"; cat "$ADHOC_OUT/ctl.txt"
