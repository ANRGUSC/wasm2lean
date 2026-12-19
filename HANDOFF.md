# Handoff, 2026-12-19 05:50 UTC

Campaign 2 of wasm2lean (brief: one prompt, workstreams A to I). Written when the work moved
to another worker. Delete this file and `handoff/` in the last pull request.

## State of `main`

A, B, C, D, F (PR 7) and G (PR 8) are merged. `main` = `08aaa0c`. Issue 6 is addressed and
left open for the maintainer to close. `bench/RESULTS.md` has sections A, D, B, F, G.
There is **no section C**, and E, H, I are not written.

## Branches (all pushed), each on top of the previous

| branch | head | state |
|---|---|---|
| `campaign2/E-properties` | this commit | code done, numbers and docs owed, no PR yet |
| `campaign2/H-rust` | `795f57c` | tracks run and committed, docs owed, no PR yet. Does not contain E's last three commits or `main` |
| `campaign2/I-use` | `a0c1eb9` | CLI, tutorial, CI green on GitHub, README. Built on H. Docs owed, no PR yet |

Order to finish: E (PR to `main`), merge E into H (PR), merge H into I (PR), final report.
PR rules, commit trailers and the PR body header are in the thread's instructions, not here.

## Environment

    export PATH=$HOME/.elan/bin:$HOME/.cargo/bin:<wabt>/bin:$PATH
    export LEAN_BIN=$(dirname $(elan which lean))
    cd lean && lake build            # Lean 4.37.1

`bench/build`, `bench/spec-suite` and `tools/node_modules` are not in git: fetch and build
scripts are in `bench/` (see `CAMPAIGN_LOG.md`, "Machine and toolchain"). 4 cores and 15 GB
were enough; three Lean processes of 3.5 GB plus a 1 MB module is the limit. Background jobs
were killed at 2 hours: use `--resume`, and split `regress.py` into several calls.

## E: what is in, what to run

Since the first full dev run (`c2-E-dev-01`, commit `e07f9c5`, committed: 913 of 1,060
loop-free pairs proved, 86.1%):

- `24a325a`: `br_table` tests as bit-vector comparisons, `x - x/y*y = x % y`, reordered
  operations, separation on a constant address (`w2l_omega`). **That commit times out on
  pairs that passed before.** Cause: a plain `rfl` in the leaf tactic evaluates two
  different bit-vector terms, and a simp discharger ran on every rule.
- `ca19a1d`: the fix (`with_reducible rfl`, unconditional `I32.isIdx_bv'`). Checked by
  hand: bits_builtin, i64_arith, div_ops, switch_sparse, bool_logic pairs proved.
- `b5e975b`: equivalence under data-segment hypotheses. `prove.data_hyps` offers
  `Mem.hasData mem off n v` for the constant-address segments of both builds, only if they
  do not contradict each other. `w2l_data` runs only after the ordinary leaf tactic failed.
  Controls `equiv-data` and `equiv-data-contradiction` pass
  (`python3 bench/controls.py --only equiv`). On `switch_dense`: 39 of 45 pairs proved
  (18 before), 16 of them under the data hypothesis; the 6 left are clang against zig, whose
  segments contradict each other. Pairs proved with `hdat*` are counted on a separate line
  of the summary and must be reported separately.

No complete run exists on the current code. A clean run was stopped at pair 325 of 755 when
the work moved (its cache is in the ignored `bench/results/c2-E-props-dev/done` of the old
container and is lost). To run, about 1 hour for the first line:

    python3 bench/regress.py --name c2-E --steps props-dev,controls,inplace,trap-store
    python3 bench/regress.py --name c2-E --steps spec,spec-cps,dev,heldout,summaries-dev,summaries-heldout
    python3 bench/regress.py --name c2-E --recheck
    python3 bench/regress.py --name c2-E --steps props-heldout      # first touch: log it, report it even if bad

At commit `24a325a` these passed: inplace, trap-store, spec and spec-cps (27,177 pass, 0
fail), controls. They have to be run again on the final commit.

Known open pairs to expect: `hexenc` clang-O0 against the others (5; Lean needs 3.5 GB and
3 minutes, then fails with a kernel deep recursion), `globals_state` (a static variable at
1024 in one build and 16384 in another: not equivalent as stated), `memgrow` (9), `utf8`
(5), AssemblyScript (5), `z_loops` (1). The 95% target for loop-free pairs was not reached in the
first run; whether it is now is not known. Loops: 89 of 104 in scope proved in the first run.

Then: `CAMPAIGN_LOG.md` section E from `handoff/E-log-draft.md` (replace `ac_rfl` by
"ordered commutativity rewriting", move the data-segment item from "Not done" to done, fill
`@@E_NUMBERS@@`), `bench/RESULTS.md` section E, PR.

## H: what is in, what to run

Committed results: `c2-H-rust-dev` 995 of 995, `c2-H-rust-heldout` first touch 230 of 230,
`c2-H-rust-ood` first touch 3,205 of 3,205 functions certified, `c2-H-rustwasi-dev-01` 407
of 408 (one run over the 120 s limit; `-slow` shows it agrees with 900 s),
`c2-H-rustwasi-heldout` first touch 105 of 105. Drafts: `handoff/H-log-draft.md`,
`handoff/H-results-draft.md`. Owed: merge E, optionally the properties on the Rust tracks
(`prove_run.py --track rust`), docs, PR.

## C follow-up (owed, belongs in the final report)

Large-modules track on the latest code, run `c2-H-large-dev` in the H tree, stopped twice
by the 2 hour limit. Seven of eight dev modules finished, every item lifted, certified and
agreeing; the per-module files were in an ignored directory and are lost, so this table is
the record (it is not a committed result: rerun before reporting):

| program | bytes | functions | instructions | items | errors | Lean wall s | Lean CPU s | peak MB |
|---|---|---|---|---|---|---|---|---|
| large_064k_a | 64595 | 404 | 25635 | 275 | 0 | 73 | 123 | 2663 |
| large_064k_b | 61283 | 377 | 24444 | 258 | 0 | 69 | 118 | 2630 |
| large_128k_a | 122842 | 769 | 48626 | 547 | 0 | 143 | 247 | 2727 |
| large_128k_b | 138136 | 804 | 56166 | 536 | 0 | 160 | 274 | 2659 |
| large_1m_a | 1276455 | 7742 | 514004 | 5407 | 0 | 2553 | 4858 | 5041 |
| large_256k_a | 263932 | 1590 | 107007 | 1096 | 0 | 295 | 557 | 2655 |
| large_512k_a | 490672 | 3075 | 194605 | 2137 | 0 | 731 | 1279 | 2839 |

CPU per instruction grows from 4.8 ms at 64 KB to 9.4 ms at 1.28 MB: close to linear, not
linear. Say so next to the axis. Not run at all: `large_1m_b` (about 75 minutes alone:
`bench/run.py eval --split dev --track large --name NAME --filter large_1m_b -j 1 --lean-jobs 2 --timeout 7000 --resume`),
the large held-out split (never touched: two modules), the large out-of-distribution set
(`bench/tracks/large/ood.json`, nine npm binaries; only brotli-wasm was run, in workstream C).

## Final report (not started)

`bench/RESULTS.md`: section C, E, H, I; one table per track (dev, held-out first touch, out
of distribution); the axis table with achieved values; the trusted list (add: to read a
data-conditional equivalence one reads `Mem.hasData`); a complete "Not done". Known entries
for "Not done": `memory.init`, `data.drop`, `table.*` (8 of 261 multi-module dev items and
part of the spec suite's skips), aliased globals in linking, Component Model and WASI 0.2,
termination of loops, loops that are nested or use memory, the compiled CPS interpreter
copies memory per store, the 12 WASI model gaps and 20 unsupported imports of the official
WASI test suite, `c_stat` directory size (4 held-out WASI items), interpreter speed on
unoptimised Rust, hexenc and the other open equivalence pairs, large held-out and
out-of-distribution if they stay unrun. Item tally for the 10,000 target: large dev 10,256
at C's commit, campaign-1 1,361, floats 1,315, WASI 354, multi 334, rust 1,225, rustwasi 513.
