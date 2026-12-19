# Regression `c2-G2`

One row per step of `bench/regress.py`.  Wall and CPU time are those of the whole step;
"largest process" is the largest resident set of any single process the step started.

| step | what | result | wall s | CPU s | largest process MB | commit |
|---|---|---|---:|---:|---:|---|
| controls | negative controls and stress cases | ok: controls and stress cases: all as expected | 220 | 250 | 1927 | `da3103d` |
| trap-store | stores after traps and exits, live instances, against Node and wasmtime | ok: 27 cases (11 of one instance, 6 of several, 5 WASI, 5 WASI of several), 163 steps: all of direct, cps, link, link-cps, node, wasmtime agree and every stated expectation holds | 7 | 7 | 44 | `da3103d` |
| spec | official core suite, direct-style interpreter | ok: files 260  commands 65529  pass 27177  fail 0  skip 38352   (15s) | 15 | 23 | 503 | `da3103d` |
| spec-cps | official core suite, the semantics itself (CPS) | ok: files 260  commands 65529  pass 27177  fail 0  skip 38352   (15s) | 15 | 24 | 512 | `da3103d` |
| dev | campaign-1 corpus, dev split | ok: ALL THREE              1133  100.00% | 402 | 703 | 2157 | `da3103d` |
| heldout | campaign-1 corpus, held-out split (regression set) | ok: ALL THREE               228  100.00% | 107 | 168 | 1798 | `da3103d` |
| fuzz | generated programs | ok: ALL THREE              1348  100.00% | 686 | 1319 | 2387 | `da3103d` (uncommitted changes) |
| wild | third-party binaries | ok: (see log) | 377 | 472 | 3737 | `da3103d` (uncommitted changes) |
| floats-dev | floats track, dev split | ok: ALL THREE              1049  100.00% | 295 | 535 | 2288 | `da3103d` (uncommitted changes) |
| floats-heldout | floats track, held-out split (touched before) | ok: ALL THREE               266  100.00% | 51 | 117 | 1812 | `da3103d` (uncommitted changes) |
| summaries-dev | stack-free summaries, dev split | ok: all                    355      1251      594      43        9  110/265   call to an import 1, calls a function without summary 15, indirect call 18, loop 549, more than 64 paths 1, recursion 64 | 949 | 1872 | 3012 | `da3103d` (uncommitted changes) |
| summaries-heldout | stack-free summaries, held-out split (touched before) | ok: all                     85       235       78      21        7   10/50    calls a function without summary 5, loop 145 | 239 | 455 | 1916 | `da3103d` (uncommitted changes) |
| trap-mutants | wrong semantics of traps, each to be caught by the trap regression | ok: ok   none                                     passes         27 cases (11 of one instance, 6 of several, 5 WASI, 5 WASI of several), 163 steps: all of direct, cps, link, link-cps agree and every stated expectation holds / 13 mutants, 13 killed by bench/trap_st | 86 | 100 | 544 | `da3103d` |
| spec-link | official core suite on the linking semantics, direct-style interpreter | ok: files 260  commands 65529  pass 27590  fail 0  skip 37939   (16s) / files that link instances 34  commands 6720  pass 761  fail 0  skip 5959 | 16 | 26 | 676 | `da3103d` |
| spec-link-cps | official core suite on the linking semantics, CPS | ok: files 260  commands 65529  pass 27590  fail 0  skip 37939   (16s) / files that link instances 34  commands 6720  pass 761  fail 0  skip 5959 | 16 | 26 | 718 | `da3103d` |
| multi-dev | programs of several modules, dev split | ok: agree with both runtimes                           257  98.47% / ALL THREE                                          253  96.93% | 305 | 589 | 4138 | `da3103d` |
| multi-heldout | programs of several modules, held-out split (touched before) | ok: agree with both runtimes                            73  100.00% / ALL THREE                                           73  100.00% | 89 | 182 | 3829 | `da3103d` |
| fuzz-link | generated programs of several modules | ok: agree with both runtimes                          3940  99.95% / ALL THREE                                         2852  72.35% | 1467 | 2263 | 2504 | `da3103d` |

Steps: 18, failed: 0.  Total wall time 5340 s (1.5 h), total CPU time 9134 s, largest process over all steps 4138 MB.
