#!/bin/bash
O=$ADHOC_OUT
echo "case plain"; ADHOC_OUT=$O/plain bash scratch/run.sh "$@"
echo "case forced old rule"; W2L_FORCE=1 W2L_OLD=1 ADHOC_OUT=$O/old bash scratch/run.sh "$@"
echo "case forced new rule"; W2L_FORCE=1 ADHOC_OUT=$O/new bash scratch/run.sh "$@"
for d in plain old new; do for f in $O/$d/*; do head -c 40000 $f > $O/$d-$(basename $f); done; rm -r $O/$d; done
