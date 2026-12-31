cd lean
lake env lean --run ../scratch/t.lean > "$ADHOC_OUT/interpreted.txt" 2>&1
sed 's/^unsafe def main/def main/' ../scratch/t.lean > T.lean
lake env lean -c T.c T.lean && lake env leanc -O3 -c T.c -o T.o && echo compiled
cat "$ADHOC_OUT/interpreted.txt"
