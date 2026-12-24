# Regression `c7`

One row per step of `bench/regress.py`.  Wall and CPU time are those of the whole step;
"largest process" is the largest resident set of any single process the step started.

| step | what | result | wall s | CPU s | largest process MB | commit |
|---|---|---|---:|---:|---:|---|
| controls | negative controls and stress cases | ok: controls and stress cases: all as expected | 298 | 335 | 1977 | `c56e67a` |
| spec-cps | official core suite, the semantics itself (CPS) | ok: files 260  commands 65529  pass 54198  fail 0  skip 11331   (17s) | 17 | 29 | 578 | `c56e67a` |
| heldout | campaign-1 corpus, held-out split (regression set) | ok: ALL THREE               228  100.00% | 68 | 134 | 1911 | `c56e67a` |
| floats-heldout | floats track, held-out split (touched before) | ok: ALL THREE               266  100.00% | 45 | 87 | 1842 | `c56e67a` |
| table-ops | random programs of table and segment instructions on two instances, against V8 and wasmtime | ok: programs 400  steps 32000 (13743 traps)  exports 41  disagreements 0  (48s) | 48 | 48 | 161 | `c56e67a` |
| simd-heldout | SIMD track, held-out split (touched before) | ok: ALL THREE                97  100.00% | 30 | 59 | 2038 | `c56e67a` |
| validate-fuzz | the validator against wasm-tools on mutated binaries | ok: 0 disagreements | 28 | 50 | 79 | `c56e67a` |
| spec-link-cps | official core suite on the linking semantics, CPS | ok: files 260  commands 65529  pass 59668  fail 0  skip 5861   (17s) / files that link instances 34  commands 6720  pass 5744  fail 0  skip 976 | 18 | 30 | 782 | `c56e67a` |

Steps: 8, failed: 0.  Total wall time 551 s (0.2 h), total CPU time 772 s, largest process over all steps 2038 MB.
