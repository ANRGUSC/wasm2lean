#!/bin/bash
# scratch/blocks.sh [TEST...]: bench/test_blocks.py on a hosted runner (all tests, or the named ones, as Blocks.test_clip).
# The examples are this repository's own (bench/contracts/example-lengths/blocks.c), so their logs may be published.
export PATH=/opt/lean/lean-4.37.1-linux/bin:$HOME/.elan/bin:$PATH
out="${ADHOC_OUT:-/tmp/adhoc}"; mkdir -p "$out"
python3 bench/test_blocks.py "$@" > "$out/blocks.txt" 2>&1
code=$?
grep -E "^(Clip|Frame|Slide|Hook|Run) \{|^(test_|Ran |OK|FAILED|ERROR|FAIL)" "$out/blocks.txt" | cut -c1-600
exit $code
