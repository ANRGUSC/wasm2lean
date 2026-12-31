# build, then trace one function; the log keeps only the notes of the run by rounds without expressions
cd lean; ( time lake build Wasm2Lean.Contract.Auto Wasm2Lean.Contract.Refute ) > "$ADHOC_OUT/build.txt" 2>&1; r=$?
grep -A8 "^error" "$ADHOC_OUT/build.txt" | cut -c1-600 | head -200 > "$ADHOC_OUT/errors.txt"; rm "$ADHOC_OUT/build.txt"
cd ..; [ $r = 0 ] || exit 1
lake() { :; }; (cd lean; command lake build) > /dev/null 2>&1
bash scratch/diag.sh "$1" "${2:-}"
grep -a -o -E "note (round [0-9]+|a return|the precondition ends|a table of [0-9]+|no proof by rounds: .{0,60}|.*now by rounds|clock .*|loops: .*|proof of .*|rounds: a value|time [a-z ]+ [0-9]+)" /tmp/log.txt | cut -c1-1500 > "$ADHOC_OUT/rounds.txt"
