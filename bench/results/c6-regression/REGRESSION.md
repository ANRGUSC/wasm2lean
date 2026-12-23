# Regression `c6`

One row per step of `bench/regress.py`.  Wall and CPU time are those of the whole step;
"largest process" is the largest resident set of any single process the step started.

| step | what | result | wall s | CPU s | largest process MB | commit |
|---|---|---|---:|---:|---:|---|
| controls | negative controls and stress cases | ok: controls and stress cases: all as expected | 476 | 394 | 1979 | `44e449b` |
| trap-store | stores after traps and exits, live instances, against Node and wasmtime | ok: 27 cases (11 of one instance, 6 of several, 5 WASI, 5 WASI of several), 163 steps: all of direct, cps, link, link-cps, node, wasmtime agree and every stated expectation holds | 9 | 7 | 44 | `44e449b` |
| inplace | stores on a memory of 257 pages are written in place (time and memory) | ok: in-place writes on a memory of 257 pages, growth by 4096 pages: all as expected | 5 | 4 | 656 | `44e449b` |
| spec | official core suite, direct-style interpreter | ok: files 260  commands 65529  pass 54198  fail 0  skip 11331   (18s) | 18 | 20 | 523 | `44e449b` |
| spec-cps | official core suite, the semantics itself (CPS) | ok: files 260  commands 65529  pass 54198  fail 0  skip 11331   (33s) | 34 | 24 | 506 | `44e449b` |
| heldout | campaign-1 corpus, held-out split (regression set) | ok: ALL THREE               228  100.00% | 182 | 184 | 1838 | `44e449b` |
| floats-heldout | floats track, held-out split (touched before) | ok: ALL THREE               266  100.00% | 113 | 114 | 1827 | `44e449b` |
| simd-ops | every fixed-width SIMD instruction on random operands, against V8 and wasmtime | ok: instructions 235  exports 372  vectors 183240  disagreements 0  (33s) | 34 | 22 | 150 | `44e449b` |
| table-ops | random programs of table and segment instructions on two instances, against V8 and wasmtime | ok: programs 400  steps 32000 (13743 traps)  exports 41  disagreements 0  (94s) | 94 | 65 | 104 | `44e449b` |
| simd-heldout | SIMD track, held-out split (touched before) | ok: ALL THREE                97  100.00% | 100 | 101 | 1913 | `44e449b` |
| validate-fuzz | the validator against wasm-tools on mutated binaries | ok: 0 disagreements | 83 | 66 | 33 | `44e449b` |
| spec-link | official core suite on the linking semantics, direct-style interpreter | ok: files 260  commands 65529  pass 59668  fail 0  skip 5861   (28s) / files that link instances 34  commands 6720  pass 5744  fail 0  skip 976 | 28 | 30 | 567 | `44e449b` |
| spec-link-cps | official core suite on the linking semantics, CPS | ok: files 260  commands 65529  pass 59668  fail 0  skip 5861   (42s) / files that link instances 34  commands 6720  pass 5744  fail 0  skip 976 | 42 | 30 | 587 | `44e449b` |

Steps: 13, failed: 0.  Total wall time 1216 s (0.3 h), total CPU time 1060 s, largest process over all steps 1979 MB.
