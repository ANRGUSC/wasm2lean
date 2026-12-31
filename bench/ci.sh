#!/bin/sh
# The fast subset of the regression: what CI runs on every push (.github/workflows/ci.yml),
# and what to run by hand before pushing.  About fifteen minutes on four cores once Lean is built.
#
#   sh bench/ci.sh
#
# Needs: Lean through elan, Node 22 with `npm ci` done in tools/, clang with the wasm32 target
# and wasm-ld, wasm-tools and both wasmtime runtimes (sh tools/fetch_ci_tools.sh,
# or $WASM_TOOLS / $WASMTIME / $WASMTIME_PY).
#
#   1  the Python sources compile
#   2  the Lean library and the four runners build (trusted definitions, tactics, proofs
#      that the direct-style interpreter equals the reference definition)
#   3  the in-place memory test, the trap-state tests of issue #6 (stores survive traps and
#      exits; direct style, continuation-passing style, Node, wasmtime) and proof that they
#      see a store that is lost (16 wrong semantics, each has to be caught), the official WASI
#      test suite and random file-system programs against Node and wasmtime, the official core test suite in both interpreters
#      and on linked instances, and all negative controls and stress cases
#   4  the tutorial, replayed: docs/TUTORIAL.md is checked against what the tools print
#
# Not here, because they take hours: the benchmark tracks.  `python3 bench/regress.py --list`
# names every step of the full regression.
set -u
cd "$(dirname "$0")/.." || exit 2
TOOLS=$(pwd)/tools
[ -x "$TOOLS/wasm-tools/wasm-tools" ] && : "${WASM_TOOLS:=$TOOLS/wasm-tools/wasm-tools}" && export WASM_TOOLS
[ -x "$TOOLS/wasmtime/wasmtime" ] && : "${WASMTIME:=$TOOLS/wasmtime/wasmtime}" && export WASMTIME
fail=0
step() { echo; echo "=== $1"; }

step "1  python sources"
python3 -m compileall -q wasm2lean bench || fail=1
python3 bench/test_regress.py || fail=1
( python3 bench/campaign3_frozen.py | cmp - bench/campaign3_frozen.json ) || fail=1
python3 bench/test_rust_report.py || fail=1
python3 -m unittest bench.test_equiv_report bench.test_campaign3_compare bench.test_observation_projection bench.test_check_scheduler bench.test_campaign3_lockstep bench.test_cat_replay bench.test_nanoda_shards bench.test_input_identity || fail=1

step "2  lean library and runners"
(cd lean && lake build Wasm2Lean w2lrun w2lspec w2lwasi w2llink Showcase.RelationalLoop) || { echo "the Lean build failed"; exit 1; }
# a proof over every instruction that no Lake target builds: it has to follow the syntax tree
(cd lean && lake env lean ../bench/loop-frozen/Relocate.lean) || fail=1
python3 -m unittest bench.test_campaign4_relocate || fail=1

step "3  regression subset"
python3 -m unittest bench.test_call_depth bench.test_depth_shards bench.test_wasi_evidence || fail=1
python3 bench/test_cli.py || fail=1
python3 bench/test_wasi_metadata.py || fail=1
python3 bench/test_unsupported.py || fail=1
python3 bench/test_contract.py || fail=1     # builds the contract prover first
python3 bench/test_loops.py || fail=1        # contracts on loops of any length
python3 bench/test_tables.py || fail=1       # contracts on constant tables at an index of many bits
python3 bench/test_runs.py || fail=1         # contracts that give a number by a long list of sorted runs
python3 bench/test_rounds.py || fail=1       # contracts on loops that repeat a step until a test succeeds, round by round
python3 bench/test_blocks.py || fail=1       # space through a pointer, copies of the smaller of two lengths
sh bench/loop-bytes/run.sh || fail=1
python3 bench/ci_build.py || fail=1          # the five corpus binaries the controls mutate
python3 bench/spec.py fetch || fail=1
python3 bench/regress.py --name ci --steps inplace,trap-store,trap-mutants,wasi-divergent,wasi-suite,wasi-suite-base,wasi-fuzz,spec,spec-cps,spec-link,controls,validate-fuzz,table-ops || fail=1
for s in spec spec-cps spec-link wasi-suite wasi-suite-base wasi-fuzz trap-mutants; do    # what the one-line results leave out
  echo "--- $s"; grep -E '^skipped, by reason|^items|^programs|agree with both|agree with each other|is met by|^  FAIL|^(ok|BAD|\?\?) ' "bench/results/ci-regression/work/$s.log" | cut -c1-240
done

step "4  tutorial and the replay page"
sh docs/tutorial/run.sh > /tmp/w2l-tutorial.log 2>&1 || { fail=1; cat /tmp/w2l-tutorial.log; }
tail -1 /tmp/w2l-tutorial.log
python3 bench/test_docs.py docs/CERTIFICATE_REPLAY.md || fail=1

echo
if [ $fail -eq 0 ]; then echo "ci: all steps passed"; else echo "ci: FAILED"; fi
exit $fail
