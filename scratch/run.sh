#!/bin/bash
# review of pull request 41; NOT FOR MERGING. Each case: full tool, then the loop route alone with a time stop.
for k in hole stop past peek_ok peek_old mask_ok; do
  python3 scratch/case.py $k > "$ADHOC_OUT/$k-full.txt" 2>&1
  echo "$k full: $(grep -c "'label': 'unconditional'" "$ADHOC_OUT/$k-full.txt") proved"
done
for k in hole stop peek_ok peek_old; do
  W2L_LOOPS=only W2L_TMAX=60 python3 scratch/case.py $k > "$ADHOC_OUT/$k-only.txt" 2>&1
  echo "$k only: $(grep -c "'label': 'unconditional'" "$ADHOC_OUT/$k-only.txt") proved"
done
exit 0
