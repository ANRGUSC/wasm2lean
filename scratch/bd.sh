# trace one function; the log keeps only the notes of the run by rounds without expressions
bash scratch/diag.sh "$1" "${2:-}"
grep -a -o -E "note (round [0-9]+|a return|the precondition ends|a table of [0-9]+|no proof by rounds: .{0,60}|.*now by rounds|clock .*|loops: .*|proof of .*|rounds: a value|time [a-z ]+ [0-9]+)" /tmp/log.txt | cut -c1-1500 > "$ADHOC_OUT/rounds.txt"
