# Campaign 3 evidence gates

Baseline: `d73caa50567f411e60aa49a39dfe4360dea76e4f`. The Campaign 2
first-touch records, item/split identities, comparison meaning, and per-case
resource bounds remain unchanged. New runs are repeats, not new first touches.

| Track | Frozen target | Current evidence |
|---|---|---|
| WASI held-out | 62 cases with complete lift, certificate, and runtime agreement | Campaign 2 first touch: 58/62. [Campaign 3 rerun](https://github.com/ANRGUSC/wasm2lean/actions/runs/50645400959): 62/62 at c26893e (all c_stat differences closed on that run). |
| WASI developer | 292 preview-1 cases | Campaign 2: 292/292; candidate repeat pending |
| Rust WASI development / held-out | 408 / 105 | Campaign 2: 407/408 in the final run; one unoptimized allocator long case timed out at 120 s; 105/105 held-out. [Campaign 3 Rust-WASI rerun](https://github.com/ANRGUSC/wasm2lean/actions/runs/50645400959/job/156274746747): 105/105 at c26893e. |
| Full regression | 31 steps | Campaign 2: 30/31 final; no claim yet for Campaign 3 |
| Loop-containing build pairs | Original 1370 dev / 350 held-out; Rust 1454 dev / 319 held-out (3493 total) | Open; track observational and whole-state verdicts separately |
| Rust loop-free observational equivalence | 536 dev / 141 held-out (677 total) | Campaign 2: 299/536 and 82/141 |
| All Rust equivalence pairs | 2450, including loops | Open; the all-pair set includes the preceding Rust comparisons |
| Rust loop-free per-export properties | 4071 loop-free functions | Open; compare functional summaries, trap, fuel, termination, frame, memory safety by property, not one aggregate |
| Third-party clean-run acceptance | Independently maintained Rust/WASI program, proof bound to exact bytes, public instructions and independent replay | [Target fixed and clean CLI smoke passed](../docs/ADOPTION.md); kernel lifting and the guest functional proof are separate gates |

No targets may disappear on retries. An unsupported or legitimately false
claim must be tracked visibly; record proof, conditional proof, refutation,
or unresolved, and report kernel-only replay separately from native-backed
proof. A full benchmark regression pass is not a substitute for the clean
third-party acceptance run. Do not claim this campaign is complete while a
required gate is open.

To audit a complete rerun against the frozen denominators, use
`python3 bench/campaign3_compare.py COHORT NEW_REPORT.json`. It rejects a
missing or extra item and classifies closed, conditional and native-backed
proof claims separately; an absent frame or memory proof is not inferred.
