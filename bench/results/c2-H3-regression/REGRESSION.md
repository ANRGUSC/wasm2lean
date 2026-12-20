# Regression `c2-H3`

One row per step of `bench/regress.py`.  Wall and CPU time are those of the whole step;
"largest process" is the largest resident set of any single process the step started.

| step | what | result | wall s | CPU s | largest process MB | commit |
|---|---|---|---:|---:|---:|---|
| controls | negative controls and stress cases | ok: controls and stress cases: all as expected | 432 | 466 | 1958 | `eaa95b6` |
| trap-store | stores after traps and exits, live instances, against Node and wasmtime | ok: 27 cases (11 of one instance, 6 of several, 5 WASI, 5 WASI of several), 163 steps: all of direct, cps, link, link-cps, node, wasmtime agree and every stated expectation holds | 10 | 11 | 63 | `eaa95b6` |
| inplace | stores on a memory of 257 pages are written in place (time and memory) | ok: in-place writes on a memory of 257 pages, growth by 4096 pages: all as expected | 6 | 6 | 462 | `eaa95b6` |
| spec | official core suite, direct-style interpreter | ok: files 260  commands 65529  pass 27177  fail 0  skip 38352   (10s) | 10 | 24 | 521 | `eaa95b6` |
| spec-cps | official core suite, the semantics itself (CPS) | ok: files 260  commands 65529  pass 27177  fail 0  skip 38352   (11s) | 11 | 28 | 519 | `eaa95b6` |
| dev | campaign-1 corpus, dev split | ok: ALL THREE              1133  100.00% | 361 | 955 | 2099 | `eaa95b6` |
| heldout | campaign-1 corpus, held-out split (regression set) | ok: ALL THREE               228  100.00% | 78 | 208 | 1906 | `eaa95b6` |
| fuzz | generated programs | ok: ALL THREE              1348  100.00% | 722 | 1833 | 2233 | `eaa95b6` |
| wild | third-party binaries | ok: (see log) | 449 | 572 | 3114 | `eaa95b6` |
| floats-dev | floats track, dev split | ok: ALL THREE              1049  100.00% | 290 | 607 | 2396 | `eaa95b6` |
| floats-heldout | floats track, held-out split (touched before) | ok: ALL THREE               266  100.00% | 44 | 115 | 1895 | `eaa95b6` |
| summaries-dev | stack-free summaries, dev split | ok: all                    355      1251      595      43        8  110/265   call to an import 1, calls a function without summary 15, indirect call 18, loop 549, more than 64 paths 1, recursion 64 | 1085 | 2135 | 3456 | `eaa95b6` |
| summaries-heldout | stack-free summaries, held-out split (touched before) | ok: all                     85       235       78      21        7   10/50    calls a function without summary 5, loop 145 | 258 | 516 | 1962 | `eaa95b6` |

Steps: 13, failed: 0.  Total wall time 3756 s (1.0 h), total CPU time 7476 s, largest process over all steps 3456 MB.
