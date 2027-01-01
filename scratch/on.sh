python3 bench/test_rounds.py > "$ADHOC_OUT/on.txt" 2>&1; echo "exit $?"; grep -aE "^row|^(FAIL|ERROR|OK|FAILED|Ran)|ok$" "$ADHOC_OUT/on.txt"
