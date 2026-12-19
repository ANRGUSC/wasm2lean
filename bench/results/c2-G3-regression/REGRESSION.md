# Regression `c2-G3`

One row per step of `bench/regress.py`.  Wall and CPU time are those of the whole step;
"largest process" is the largest resident set of any single process the step started.

| step | what | result | wall s | CPU s | largest process MB | commit |
|---|---|---|---:|---:|---:|---|
| controls | negative controls and stress cases | ok: controls and stress cases: all as expected | 232 | 261 | 1918 | `6a3201b` |
| trap-store | stores after traps and exits, live instances, against Node and wasmtime | ok: 27 cases (11 of one instance, 6 of several, 5 WASI, 5 WASI of several), 163 steps: all of direct, cps, link, link-cps, node, wasmtime agree and every stated expectation holds | 10 | 7 | 44 | `6a3201b` |
| inplace | stores on a memory of 257 pages are written in place (time and memory) | ok: in-place writes on a memory of 257 pages: all as expected | 3 | 3 | 180 | `6a3201b` |
| spec | official core suite, direct-style interpreter | ok: files 260  commands 65529  pass 27177  fail 0  skip 38352   (16s) | 16 | 24 | 502 | `6a3201b` |
| spec-cps | official core suite, the semantics itself (CPS) | ok: files 260  commands 65529  pass 27177  fail 0  skip 38352   (15s) | 15 | 25 | 512 | `6a3201b` |
| dev | campaign-1 corpus, dev split | ok: ALL THREE              1133  100.00% | 376 | 726 | 2044 | `e9ac0ef` |
| heldout | campaign-1 corpus, held-out split (regression set) | ok: ALL THREE               228  100.00% | 86 | 169 | 1882 | `e9ac0ef` |
| fuzz | generated programs | ok: ALL THREE              1348  100.00% | 630 | 1318 | 2411 | `e9ac0ef` |
| wild | third-party binaries | ok: (see log) | 353 | 458 | 3755 | `e9ac0ef` |
| floats-dev | floats track, dev split | ok: ALL THREE              1049  100.00% | 218 | 438 | 2331 | `e9ac0ef` |
| floats-heldout | floats track, held-out split (touched before) | ok: ALL THREE               266  100.00% | 50 | 100 | 1831 | `e9ac0ef` |
| summaries-dev | stack-free summaries, dev split | ok: all                    355      1251      595      43        8  110/265   call to an import 1, calls a function without summary 15, indirect call 18, loop 549, more than 64 paths 1, recursion 64 | 884 | 1712 | 3374 | `e9ac0ef` |
| summaries-heldout | stack-free summaries, held-out split (touched before) | ok: all                     85       235       78      21        7   10/50    calls a function without summary 5, loop 145 | 199 | 388 | 1914 | `e9ac0ef` |
| trap-mutants | wrong semantics of traps, each to be caught by the trap regression | ok: ok   none                                     passes         27 cases (11 of one instance, 6 of several, 5 WASI, 5 WASI of several), 163 steps: all of direct, cps, link, link-cps agree and every stated expectation holds / 13 mutants, 13 killed by bench/trap_st | 99 | 108 | 543 | `6a3201b` |
| spec-link | official core suite on the linking semantics, direct-style interpreter | ok: files 260  commands 65529  pass 27590  fail 0  skip 37939   (15s) / files that link instances 34  commands 6720  pass 761  fail 0  skip 5959 | 15 | 26 | 675 | `6a3201b` |
| spec-link-cps | official core suite on the linking semantics, CPS | ok: files 260  commands 65529  pass 27590  fail 0  skip 37939   (15s) / files that link instances 34  commands 6720  pass 761  fail 0  skip 5959 | 16 | 27 | 718 | `6a3201b` |
| multi-dev | programs of several modules, dev split | ok: agree with both runtimes                           257  98.47% / ALL THREE                                          253  96.93% | 316 | 622 | 4134 | `6a3201b` |
| multi-heldout | programs of several modules, held-out split (touched before) | ok: agree with both runtimes                            73  100.00% / ALL THREE                                           73  100.00% | 90 | 178 | 3832 | `6a3201b` |
| fuzz-link | generated programs of several modules | ok: agree with both runtimes                          3940  99.95% / ALL THREE                                         2852  72.35% | 1091 | 2463 | 2496 | `6a3201b` |

Steps: 19, failed: 0.  Total wall time 4698 s (1.3 h), total CPU time 9053 s, largest process over all steps 4134 MB.
