cd lean
( time timeout 250 lake env lean ../scratch/Om.lean ) > "$ADHOC_OUT/om.txt" 2>&1
W=$(find $ADHOC_IMAGES -name "D45*.wasm" | head -1)
timeout 200 lake env lean --run ../scratch/Probe.lean $W 1 $1 > "$ADHOC_OUT/probe.txt" 2>&1
cat "$ADHOC_OUT/om.txt" "$ADHOC_OUT/probe.txt"
