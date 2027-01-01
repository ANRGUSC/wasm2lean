# one Lean file without the library
cd lean; f=$1; ( time timeout 300 lean -Dprofiler=true ../scratch/$f ) > "$ADHOC_OUT/out.txt" 2>&1; head -c 5000 "$ADHOC_OUT/out.txt"
