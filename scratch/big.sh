#!/bin/bash
cd lean && lake env lean ../scratch/big.lean > "$ADHOC_OUT/big.txt" 2>&1; echo "case exit $?"; cat "$ADHOC_OUT/big.txt"
cd .. && bash scratch/run.sh "$@"
