#!/bin/bash
# scratch/tests.sh FILE [TEST...]: one of the test files of bench/ on a hosted runner (bench/test_loops.py Loops.test_scan), own examples only
export PATH=/opt/lean/lean-4.37.1-linux/bin:$HOME/.elan/bin:$PATH
out="${ADHOC_OUT:-/tmp/adhoc}"; mkdir -p "$out"
python3 "$@" > "$out/tests.txt" 2>&1
code=$?
grep -E "^[A-Z][a-z]+ \{|^(test_|Ran |OK|FAILED|ERROR|FAIL)|Error" "$out/tests.txt" | cut -c1-500
exit $code
