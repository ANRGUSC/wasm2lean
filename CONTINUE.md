# Continue here: wasm2lean campaign 2, workstreams E, H, I

Written 2026-12-19 14:55 UTC for the next worker. Supersedes `HANDOFF.md`. Delete this file,
`HANDOFF.md` and `handoff/` in the last pull request (I).

Read first: the campaign brief (one prompt, workstreams A to I, in the project thread),
`CONTRIBUTING.md`, `CAMPAIGN_LOG.md` (sections "Workstream E", "Workstream H",
"Workstream I", "C follow-up"), `bench/RESULTS.md`. The invariants that matter most here:
every certificate kernel-checked, no `sorry`, equations on `propext`, `Classical.choice`,
`Quot.sound` only; `bv_decide` / `native_decide` counted apart; the Python lifter is
untrusted (one negative control per new feature); held-out runs are logged in
`bench/results/HELDOUT_TOUCHES.log` and the first touch is the number reported; never
weaken a metric; one PR per workstream; full regression per PR.

## Where things are

| branch | head | state |
|---|---|---|
| `main` | `80c62d4` | A, B, C, D, F, G merged; `CONTRIBUTING.md` |
| `campaign2/E-properties` | `aabcb2c` | **PR #9 open** (assigned to the owner): final numbers, RESULTS section E, regression `c2-E3`. Nothing left to do but answer review |
| `campaign2/H-rust` | `15e1877` | E merged in; H log, regression `c2-H2` (all green); two new commits: `regress.py` Rust steps (`--steps rust`), and the prover fix below. **No PR yet** |
| `campaign2/I-use` | this commit | on top of an older H (`26d9c49`): lookup fix, large track, nanoda, split of equation files, README trust paragraph, CI green on GitHub. **No PR yet** |

Merge order: #9, then H (PR to `main`, note it contains E), then I (merge final H into I first).

## Done since the handoff (all pushed)

- **E** final: dev frame contracts 1,250 / 1,251; 621 / 621 loop-free functions with exact
  trap condition and fuel bound; build pairs, loop-free, 1,018 / 1,060 = 96.0% (kernel 732,
  `bv_decide` 286; 994 = 93.8% without a data-segment hypothesis); whole state 761 (71.8%).
  Held-out first touch: 235 / 235 frame, 85 / 85 loop-free, pairs 126 / 141 = 89.4%
  (15 open, all `wasm-opt -O3`, explained in the log). Regression `c2-E3`, 11 steps green.
- **C follow-up** (`campaign2/I-use`): large dev 15,586 / 15,586 (8 modules, two of 1.28 and
  1.29 MB), held-out first touch 3,359 / 3,359. Lookup fix `3e62107` (`funcs.atJ`,
  `invoke_succ_at`): 1 MB module Lean 4,798 s → 2,865 s. Equation files of giant functions
  (`4a7532f`, `FN_FILE_BYTES`, `EQ_FILE_BYTES` in `lift.py`): tree-sitter's lexer 11 GB and
  unfinished → 2.6 GB, 94 s; controls `split-eqs-*` pass (`c2-C4-split-controls`).
- **Trust**: `bench/nanoda.py`; nanoda accepted the tutorial, 64 KB (204,199 declarations)
  and 256 KB (247,230) modules and refused the `sorry` and `native_decide` controls
  (`c2-C3-nanoda-*`). README has a paragraph.
- **H**: tracks done earlier (rust 995/995 dev, 230/230 held-out; rustwasi 407/408 dev,
  105/105 held-out; OOD 3,205/3,205 functions). Prover fix `15e1877`: Lean writes no
  `.olean` for a property file with an error, so one failed summary used to sink every build
  comparison of that module (41 of 145 Rust dev modules); the file is now compiled a second
  time without the failed functions and their callers.

## What is left, in order, with commands

Environment: `. ~/env.sh` style setup as in `HANDOFF.md` ("Environment"); for direct Lean
runs `ulimit -s unlimited`. `bench/build`, `bench/spec-suite`, `tools/node_modules`,
`lean/Generated` and every `done/` directory except the one committed below are **not in
git**: a fresh container must rebuild them (`CAMPAIGN_LOG.md`, "Machine and toolchain").
Memory is the constraint (15 GB, 4 cores): one heavy job at a time; the Rust property runs
need a watchdog that stops a Lean process above 7 GB (`handoff/scratch/watch_rust.sh`, run
it in the background, report every kill as "Lean did not finish").

1. **H: Rust properties, dev** (branch `campaign2/H-rust`; about 4 to 6 hours from
   scratch: modules 1.5 h, then 290 build comparisons at 1 to 4 min each with `-j 2`):

       python3 -u bench/prove_run.py --split dev --track rust --name c2-H-rust-props-dev -j 2 --resume

   Known in the first pass: many "not derived" are `simp` running out of its step limit
   (4,000,000; same limit as E, do not change it without saying so); `s_map` `rustc-O0`
   hits the 900 s timeout; `s_map` O1/O3, `s_text` O0, `n_fixed` wopt-O3 were stopped by
   the 7 GB watchdog. Afterwards those watchdog-stopped modules may be run again alone with
   a higher limit (say so in the results).
2. **H: held-out first touch** (logged automatically; on a clean commit):

       python3 -u bench/prove_run.py --split heldout --track rust --name c2-H-rust-props-heldout -j 2 --resume

3. **H: write up and PR.** Fill `@@H_PROPS@@` in `handoff/scratch/H-section.md` from the two
   `summary.txt` files (frame contracts, loop-free summaries / trap conditions / fuel bounds,
   loop trap-freedom, build pairs proved by build pair, kernel vs `bv_decide`, what failed and
   why), append the section to `bench/RESULTS.md` on H, update "Not done in H" in the log
   (the "push-button properties ... if they were run" bullet), commit, push, open the PR
   (base `main`; say it contains E and should merge after #9), assign the owner, subscribe.
4. **C: finish the large rerun** (branch `campaign2/I-use`): the per-module results of
   `c2-C3-large-dev` are committed in `bench/results/c2-C3-large-dev/done/` except
   `large_1m_b`. Run once more without a filter; it reruns only `1m_b` (about 1 hour):

       python3 -u bench/run.py eval --split dev --track large --name c2-C3-large-dev -j 1 --lean-jobs 1 --timeout 12000 --resume

5. **C: OOD large modules** (9 npm binaries in `bench/tracks/large/ood.json`, pinned by
   hash, never committed). Fetch them (into `bench/build/ood-large`, which git ignores; the
   general `bench/fetch_npm.py LIST OUTDIR` does the same), then run alone, hours:

       python3 -I bench/tracks/large/fetch_ood.py
       python3 -u bench/wild.py --dir bench/build/ood-large --name c2-C2-large-ood --prefix O_ --by-size --resume -j 1 --timeout 30000

   `brotli_wasm` was run in C and `tree_sitter` was used to find the equation-file problem:
   neither is a first touch (the touch log says so). The other seven are.
6. **C: scaling figure and tables**:

       python3 bench/scaling.py c2-C2-large-dev="before the fix (c92b04c)" c2-C3-large-dev="after the fix" --ood c2-C2-large-ood --out bench/results/c2-C3-large-dev
       python3 handoff/scratch/fill_c.py .      # prints the dev, held-out, OOD tables

   Put them into `handoff/scratch/C-results.md` (placeholders `@@C_DEV@@`, `@@C_HELDOUT@@`,
   `@@C_OOD@@`, `@@C_SCALING@@`; point the figure at `results/c2-C3-large-dev/scaling.svg`)
   and add it to `bench/RESULTS.md` as section C (main has no section C yet).
7. **Final report** in `bench/RESULTS.md` on I: section I (CLI, tutorial, CI, nanoda: take it
   from the log), "Campaign 2 at a glance" from `handoff/scratch/final-summary.md`
   (placeholders `@@AX_*`), the trusted list (README "What is trusted"), and "Not done" from
   `handoff/scratch/notdone.md` (placeholders `@@ND_*`; the nanoda line names what was
   re-checked). Item count for the axis (all tracks, lifted + certified + agreeing / total):
   corpus 1,361 / 1,361; floats 1,315 / 1,315; WASI 350 / 354; multi-module 326 / 334;
   rust 1,225 / 1,225; rustwasi 512 / 513; large 18,945 / 18,945; about 24,034 of 24,047,
   of which 18,945 are functions of the generated large track (say so).
8. **I: full regression** after merging final H into I (the lookup fix touches every
   certificate): `python3 bench/regress.py --name c2-I --steps <list>` in several calls of
   under 2 hours each (`--list` shows the steps; include `link`, `rust`, `wasi-dev`,
   `wasi-heldout`, the summaries and the property steps). Then delete `CONTINUE.md`,
   `HANDOFF.md`, `handoff/`, commit, push, check CI, open the I PR (stacked on H), assign,
   subscribe, report the links.

## Optional, if time allows

- nanoda on a 1 MB module (`python3 bench/nanoda.py B_large_large_1m_a_clang_O2 --name ...`,
  needs the module's `.olean` files and probably 8+ GB).
- Raise the property `simp` step limit for the Rust track only if reported as a separate,
  labelled run.
