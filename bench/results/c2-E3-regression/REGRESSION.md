# Regression `c2-E3`

One row per step of `bench/regress.py`.  Wall and CPU time are those of the whole step;
"largest process" is the largest resident set of any single process the step started.

| step | what | result | wall s | CPU s | largest process MB | commit |
|---|---|---|---:|---:|---:|---|
| controls | negative controls and stress cases | ok: controls and stress cases: all as expected | 333 | 376 | 1928 | `c3d109e` |
| trap-store | stores after traps and exits, live instances, against Node and wasmtime | ok: 27 cases (11 of one instance, 6 of several, 5 WASI, 5 WASI of several), 163 steps: all of direct, cps, link, link-cps, node, wasmtime agree and every stated expectation holds | 7 | 8 | 44 | `c3d109e` |
| inplace | stores on a memory of 257 pages are written in place (time and memory) | ok: in-place writes on a memory of 257 pages: all as expected | 3 | 3 | 180 | `c3d109e` |
| spec | official core suite, direct-style interpreter | ok: files 260  commands 65529  pass 27177  fail 0  skip 38352   (13s) | 13 | 25 | 522 | `c3d109e` |
| spec-cps | official core suite, the semantics itself (CPS) | ok: files 260  commands 65529  pass 27177  fail 0  skip 38352   (13s) | 13 | 26 | 512 | `c3d109e` |
| dev | campaign-1 corpus, dev split | ok: ALL THREE              1133  100.00% | 345 | 828 | 2050 | `c3d109e` |
| heldout | campaign-1 corpus, held-out split (regression set) | ok: ALL THREE               228  100.00% | 77 | 184 | 1882 | `c3d109e` |
| summaries-dev | stack-free summaries, dev split | ok: all                    355      1251      595      43        8  110/265   call to an import 1, calls a function without summary 15, indirect call 18, loop 549, more than 64 paths 1, recursion 64 | 1418 | 2106 | 3410 | `c3d109e` |
| summaries-heldout | stack-free summaries, held-out split (touched before) | ok: all                     85       235       78      21        7   10/50    calls a function without summary 5, loop 145 | 244 | 465 | 1927 | `c3d109e` |
| props-dev | push-button properties and build equivalence, dev split | ok: frame contract (theorem fN.frame, checked with the module): 1250 of 1251 (99.9%) / proved equivalent: 1018 of 1060 (96.0%)  (kernel only 732, with bv_decide 286) / proved equivalent on the whole state (FRes.state: also the memory outside the stack frames and the globals, after a return, a trap or an exit): 761 of 1060 (71.8%)  (kernel only 584, with bv_decide 177; under a data-segment hypothesis 8 | 7106 | 12451 | 7111 | `c3d109e` |
| props-heldout | push-button properties and build equivalence, held-out split | ok: frame contract (theorem fN.frame, checked with the module): 235 of 235 (100.0%) / proved equivalent: 126 of 141 (89.4%)  (kernel only 114, with bv_decide 12) / proved equivalent on the whole state (FRes.state: also the memory outside the stack frames and the globals, after a return, a trap or an exit): 96 of 141 (68.1%)  (kernel only 88, with bv_decide 8; under a data-segment hypothesis 0) | 286 | 542 | 1751 | `577708e` (uncommitted changes) |

Steps: 11, failed: 0.  Total wall time 9845 s (2.7 h), total CPU time 17014 s, largest process over all steps 7111 MB.
