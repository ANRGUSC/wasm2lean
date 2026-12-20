#!/bin/sh
# Every command of docs/TUTORIAL.md, in order, with a check of what the tutorial says comes out.
#   sh docs/tutorial/run.sh            (from the repository root; needs clang with the wasm32
#                                       target, wasm-ld, and the Lean library built in lean/)
# Exit status 0: the tutorial is true of this checkout.
set -u
cd "$(dirname "$0")/../.." || exit 2
T=docs/tutorial
W2L="python3 -m wasm2lean"
fail=0
expect() {   # expect FILE PATTERN: the output must have a line that matches
    if ! grep -Eq -- "$2" "$1"; then echo "MISSING in $1: $2"; fail=1; fi
}
EXPORTS="-Wl,--export=sat_add -Wl,--export=midpoint -Wl,--export=safe_div -Wl,--export=plain_div -Wl,--export=gcd -Wl,--export=fill"
CC="clang --target=wasm32 -nostdlib -fno-builtin -Wl,--no-entry $EXPORTS"
OUT=$(mktemp -d)

echo "== 1. compile"
$CC -O1 -o $T/tut.wasm $T/tut.c || exit 2
$CC -O0 -o $T/tut-O0.wasm $T/tut.c || exit 2

echo "== 2. lift and certify"
$W2L check $T/tut.wasm > $OUT/check.txt 2>&1; rc=$?
cat $OUT/check.txt
[ $rc -eq 0 ] || { echo "check: exit status $rc"; fail=1; }
expect $OUT/check.txt '^decode certificate: accepted by the kernel'
expect $OUT/check.txt '^equations: 6 of 6 functions fully accepted'
expect $OUT/check.txt 'axioms of the equations: Classical.choice, Quot.sound, propext; of the decode certificate: Classical.choice, Quot.sound, propext'
expect $OUT/check.txt '^RESULT: certified'

echo "== 3. one property of one function"
$W2L prove no-trap safe_div $T/tut.wasm > $OUT/safe_div.txt 2>&1; rc=$?
cat $OUT/safe_div.txt
[ $rc -eq 0 ] || { echo "prove no-trap safe_div: exit status $rc"; fail=1; }
expect $OUT/safe_div.txt '^PROVED  `safe_div` never traps'
$W2L prove no-trap plain_div $T/tut.wasm > $OUT/plain_div.txt 2>&1; rc=$?
cat $OUT/plain_div.txt
[ $rc -eq 1 ] || { echo "prove no-trap plain_div: exit status $rc, expected 1"; fail=1; }
expect $OUT/plain_div.txt '^NOT PROVED  `plain_div` traps for some inputs'
expect $OUT/plain_div.txt 'I32.isZero a1 \|\| I32.divSOvf a0 a1'

echo "== 4. everything, for every export"
$W2L prove all --exports $T/tut.wasm > $OUT/all.txt 2>&1; rc=$?
cat $OUT/all.txt
[ $rc -eq 1 ] || { echo "prove all --exports: exit status $rc, expected 1 (plain_div traps)"; fail=1; }
expect $OUT/all.txt '^sat_add +proved +proved +changes nothing'
expect $OUT/all.txt '^midpoint +proved +proved +changes nothing'
expect $OUT/all.txt '^safe_div +proved'
expect $OUT/all.txt '^plain_div +traps for some inputs +proved +changes nothing'
expect $OUT/all.txt '^gcd +proved +not attempted +changes nothing'
expect $OUT/all.txt '^fill +not attempted +not attempted +writes'
expect $OUT/all.txt '^PROVED  `gcd` never traps \(it has 1 loop'

echo "== 5. two builds of the same source"
$W2L equiv $T/tut-O0.wasm $T/tut.wasm > $OUT/equiv.txt 2>&1; rc=$?
cat $OUT/equiv.txt
[ $rc -eq 1 ] || { echo "equiv: exit status $rc, expected 1 (two loops remain open)"; fail=1; }
expect $OUT/equiv.txt '^Observations: 4 of 6 proved, 0 not proved, 2 not attempted'
expect $OUT/equiv.txt '^Whole state: 4 of 6 proved, 0 not proved, 2 not attempted'
expect $OUT/equiv.txt '^Loop-free observations: 4 of 4 proved'
expect $OUT/equiv.txt '^      Required hypotheses: hsp, hmem'
expect $OUT/equiv.txt '^      Initially equal globals'
expect $OUT/equiv.txt '^      Initially equal stack pointers'
for func in midpoint plain_div safe_div sat_add gcd fill; do
    case $func in
        gcd|fill) status='NOT ATTEMPTED' ;;
        *) status='PROVED' ;;
    esac
    # Check both verdicts under the right export even if the totals are unchanged.
    awk -v fn="$func" -v status="$status" '
      /^  [a-z_]+$/ { selected = ($1 == fn) }
      selected && index($0, "    Observations: " status) == 1 { obs++ }
      selected && index($0, "    Whole state: " status) == 1 { state++ }
      END { exit (obs != 1 || state != 1) }
    ' "$OUT/equiv.txt" || { echo "Unexpected comparison for $func"; fail=1; }
done

# Keep this narrower comparison separate from the summaries imported in step 6.
$W2L equiv $T/tut-O0.wasm $T/tut.wasm --func safe_div --func midpoint -d "$OUT/pair" > "$OUT/pair.txt" 2>&1; rc=$?
cat "$OUT/pair.txt"
[ $rc -eq 0 ] || { echo "selected equiv: exit status $rc, expected 0"; fail=1; }
expect "$OUT/pair.txt" '^Observations: 2 of 2 proved, 0 not proved, 0 not attempted'
expect "$OUT/pair.txt" '^Whole state: 2 of 2 proved, 0 not proved, 0 not attempted'

echo "== 6. theorems of your own"
$W2L lean $T/Properties.lean > $OUT/own.txt 2>&1; rc=$?
cat $OUT/own.txt
[ $rc -eq 0 ] || { echo "lean Properties.lean: exit status $rc"; fail=1; }
expect $OUT/own.txt '^Tut.sat_add_spec: proved, kernel only'
expect $OUT/own.txt '^Tut.midpoint_between: proved, kernel only'
expect $OUT/own.txt "^Tut.midpoint_between': proved, NOT kernel only"

rm -rf "$OUT"
if [ $fail -eq 0 ]; then echo "tutorial: every step came out as written"; else echo "tutorial: NOT as written"; fi
exit $fail
