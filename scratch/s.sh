bash scratch/build.sh || exit 1
cd lean; timeout 200 lake env lean ../scratch/S.lean > "$ADHOC_OUT/s.txt" 2>&1
