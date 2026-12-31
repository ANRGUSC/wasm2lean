python3 "$@" -v > "$ADHOC_OUT/test.txt" 2>&1; r=$?; grep -a -E "^test_|\.\.\. |^Ran|^OK|^FAILED|^FAIL|^ERROR" "$ADHOC_OUT/test.txt" | cut -c1-160; exit $r
