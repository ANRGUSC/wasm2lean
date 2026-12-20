# Regression `full-50593723134`

One row per step of `bench/regress.py`.  Wall and CPU time are those of the whole step;
"largest process" is the largest resident set of any single process the step started.

| step | what | result | wall s | CPU s | largest process MB | commit |
|---|---|---|---:|---:|---:|---|
| controls | negative controls and stress cases | ok: controls and stress cases: all as expected | 343 | 394 | 1987 | `72bc76b` |
| trap-store | stores after traps and exits, live instances, against Node and wasmtime | ok: 27 cases (11 of one instance, 6 of several, 5 WASI, 5 WASI of several), 163 steps: all of direct, cps, link, link-cps, node, wasmtime agree and every stated expectation holds | 8 | 8 | 53 | `72bc76b` |
| inplace | stores on a memory of 257 pages are written in place (time and memory) | ok: in-place writes on a memory of 257 pages, growth by 4096 pages: all as expected | 3 | 3 | 657 | `72bc76b` |
| spec | official core suite, direct-style interpreter | ok: files 260  commands 65529  pass 27177  fail 0  skip 38352   (12s) | 12 | 30 | 524 | `72bc76b` |
| spec-cps | official core suite, the semantics itself (CPS) | ok: files 260  commands 65529  pass 27177  fail 0  skip 38352   (12s) | 12 | 30 | 522 | `72bc76b` |
| dev | campaign-1 corpus, dev split | ok: ALL THREE              1133  100.00% | 268 | 744 | 2118 | `72bc76b` |
| heldout | campaign-1 corpus, held-out split (regression set) | ok: ALL THREE               228  100.00% | 63 | 175 | 1928 | `72bc76b` |
| fuzz | generated programs | ok: ALL THREE              1348  100.00% | 345 | 1000 | 2492 | `72bc76b` |
| wild | third-party binaries | ok: modules 27   functions 427   lifted 423 (99.1%)   certified 423 (99.1%) | 210 | 270 | 3836 | `72bc76b` |
| floats-dev | floats track, dev split | ok: ALL THREE              1049  100.00% | 155 | 412 | 2398 | `72bc76b` (uncommitted changes) |
| floats-heldout | floats track, held-out split (touched before) | ok: ALL THREE               266  100.00% | 36 | 95 | 1908 | `72bc76b` (uncommitted changes) |
| floats-ood | floats, out of distribution (touched before) | ok: modules 10   functions 2543   lifted 2542 (100.0%)   certified 2542 (100.0%) | 842 | 1936 | 3726 | `72bc76b` |
| summaries-dev | stack-free summaries, dev split | ok: all                    355      1251      595      43        8  110/265   call to an import 1, calls a function without summary 15, indirect call 18, loop 549, more than 64 paths 1, recursion 64 | 804 | 1624 | 3464 | `72bc76b` |
| summaries-heldout | stack-free summaries, held-out split (touched before) | ok: all                     85       235       78      21        7   10/50    calls a function without summary 5, loop 145 | 185 | 373 | 1983 | `72bc76b` |
| props-dev | push-button properties and build equivalence, dev split | ok: frame contract (theorem fN.frame, checked with the module): 1250 of 1251 (99.9%) / proved equivalent: 1018 of 1060 (96.0%)  (kernel only 732, with bv_decide 286) / proved equivalent on the whole state (FRes.state: also the memory outside the stack frames and the globals, after a return, a trap or an exit): 761 of 1060 (71.8%)  (kernel only 584, with bv_decide 177; under a data-segment hypothesis 8 | 4230 | 8286 | 6145 | `72bc76b` |
| props-heldout | push-button properties and build equivalence, held-out split | ok: frame contract (theorem fN.frame, checked with the module): 235 of 235 (100.0%) / proved equivalent: 126 of 141 (89.4%)  (kernel only 114, with bv_decide 12) / proved equivalent on the whole state (FRes.state: also the memory outside the stack frames and the globals, after a return, a trap or an exit): 96 of 141 (68.1%)  (kernel only 88, with bv_decide 8; under a data-segment hypothesis 0) | 172 | 349 | 1804 | `72bc76b` |
| large-dev | large modules, dev split | ok: ALL THREE             15586  100.00% | 4338 | 9109 | 5136 | `72bc76b` |
| wasi-dev | WASI track, dev split | ok: agree with both runtimes   292  100.00% / ALL THREE                  292  100.00% | 2562 | 5139 | 4130 | `72bc76b` (uncommitted changes) |
| wasi-heldout | WASI track, held-out split | **FAILED:** agree with both runtimes    58  93.55% / ALL THREE                   58  93.55% | 447 | 908 | 3800 | `72bc76b` (uncommitted changes) |
| wasi-ood | WASI, the official wasi-testsuite (out of distribution) | ok: agree with both runtimes    40  55.56% / ALL THREE                   40  55.56% | 3029 | 6129 | 4682 | `72bc76b` |
| wasi-divergent | WASI programs on which the reference runtimes disagree | ok: 3 programs, 0 disagreements with the runtime of the same kind | 0 | 0 | 50 | `72bc76b` (uncommitted changes) |
| trap-mutants | wrong semantics of traps, each to be caught by the trap regression | ok: ok   none                                     passes         27 cases (11 of one instance, 6 of several, 5 WASI, 5 WASI of several), 163 steps: all of direct, cps, link, link-cps agree and every stated expectation holds / 13 mutants, 13 killed by bench/trap_store.py; the unmodified copy passes  (61 s) | 61 | 87 | 563 | `72bc76b` (uncommitted changes) |
| spec-link | official core suite on the linking semantics, direct-style interpreter | ok: files 260  commands 65529  pass 27590  fail 0  skip 37939   (9s) / files that link instances 34  commands 6720  pass 761  fail 0  skip 5959 | 9 | 21 | 629 | `72bc76b` (uncommitted changes) |
| spec-link-cps | official core suite on the linking semantics, CPS | ok: files 260  commands 65529  pass 27590  fail 0  skip 37939   (9s) / files that link instances 34  commands 6720  pass 761  fail 0  skip 5959 | 9 | 21 | 720 | `72bc76b` (uncommitted changes) |
| multi-dev | programs of several modules, dev split | ok: agree with both runtimes                           257  98.47% / ALL THREE                                          253  96.93% | 211 | 455 | 4197 | `72bc76b` (uncommitted changes) |
| multi-heldout | programs of several modules, held-out split (touched before) | ok: agree with both runtimes                            73  100.00% / ALL THREE                                           73  100.00% | 60 | 132 | 3888 | `72bc76b` (uncommitted changes) |
| fuzz-link | generated programs of several modules | ok: agree with both runtimes                          3940  99.95% / ALL THREE                                         2852  72.35% | 762 | 1988 | 2567 | `72bc76b` (uncommitted changes) |
| rust-dev | Rust track, dev split | ok: ALL THREE               995  100.00% | 1988 | 4092 | 5148 | `72bc76b` |
| rust-heldout | Rust track, held-out split (touched before) | ok: ALL THREE               230  100.00% | 415 | 804 | 3212 | `72bc76b` |
| rustwasi-dev | Rust WASI track, dev split (120 s per run) | ok: agree with both runtimes   407  99.75% / ALL THREE                  407  99.75% | 3418 | 6902 | 3008 | `72bc76b` |
| rustwasi-heldout | Rust WASI track, held-out split (touched before) | ok: agree with both runtimes   105  100.00% / ALL THREE                  105  100.00% | 783 | 1532 | 2924 | `72bc76b` |

Steps: 31, failed: 1.  Total wall time 25782 s (7.2 h), total CPU time 53052 s, largest process over all steps 6145 MB.
