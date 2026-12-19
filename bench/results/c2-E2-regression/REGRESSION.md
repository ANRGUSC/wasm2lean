# Regression `c2-E2`

One row per step of `bench/regress.py`.  Wall and CPU time are those of the whole step;
"largest process" is the largest resident set of any single process the step started.

| step | what | result | wall s | CPU s | largest process MB | commit |
|---|---|---|---:|---:|---:|---|
| controls | negative controls and stress cases | ok: controls and stress cases: all as expected | 347 | 392 | 1935 | `2ef333c` |
| trap-store | stores after traps and exits, live instances, against Node and wasmtime | ok: 27 cases (11 of one instance, 6 of several, 5 WASI, 5 WASI of several), 163 steps: all of direct, cps, link, link-cps, node, wasmtime agree and every stated expectation holds | 8 | 8 | 47 | `2ef333c` |
| inplace | stores on a memory of 257 pages are written in place (time and memory) | ok: in-place writes on a memory of 257 pages: all as expected | 3 | 3 | 180 | `2ef333c` |
| spec | official core suite, direct-style interpreter | ok: files 260  commands 65529  pass 27177  fail 0  skip 38352   (13s) | 13 | 26 | 522 | `2ef333c` (uncommitted changes) |
| spec-cps | official core suite, the semantics itself (CPS) | ok: files 260  commands 65529  pass 27177  fail 0  skip 38352   (13s) | 13 | 27 | 520 | `2ef333c` (uncommitted changes) |
| dev | campaign-1 corpus, dev split | ok: ALL THREE              1133  100.00% | 327 | 785 | 2052 | `2ef333c` |
| heldout | campaign-1 corpus, held-out split (regression set) | ok: ALL THREE               228  100.00% | 72 | 170 | 1879 | `2ef333c` |
| summaries-dev | stack-free summaries, dev split | ok: all                    355      1251      593      42       10  109/265   call to an import 1, calls a function without summary 15, indirect call 18, loop 549, more than 64 paths 1, recursion 64 | 1393 | 2777 | 9898 | `2ef333c` (uncommitted changes) |
| props-dev | push-button properties and build equivalence, dev split | ok: frame contract (theorem fN.frame, checked with the module): 1250 of 1251 (99.9%) / proved equivalent: 1018 of 1060 (96.0%)  (kernel only 732, with bv_decide 286) / proved equivalent on the whole state (FRes.state: also the memory outside the stack frames and the globals, after a return, a trap or an exit): 761 of 1060 (71.8%)  (kernel only 584, with bv_decide 177; under a data-segment hypothesis 8 | 4161 | 7749 | 5854 | `28477bc` |

Steps: 9, failed: 0.  Total wall time 6337 s (1.8 h), total CPU time 11937 s, largest process over all steps 9898 MB.
