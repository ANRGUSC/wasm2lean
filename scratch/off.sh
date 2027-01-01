# the tests of the pull request with the rounds route switched off: those that ask for the route must fail
export W2L_LOOPS=never
python3 bench/test_rounds.py Rounds.test_echo Rounds.test_ball Rounds.test_scarf Rounds.test_control_peel > "$ADHOC_OUT/off.txt" 2>&1; echo "exit $?"; grep -aE "^row|^(FAIL|ERROR|OK|FAILED|Ran)" "$ADHOC_OUT/off.txt"
