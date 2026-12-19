# Regression `c2-F`

One row per step of `bench/regress.py`.  Wall and CPU time are those of the whole step;
"largest process" is the largest resident set of any single process the step started.

| step | what | result | wall s | CPU s | largest process MB | commit |
|---|---|---|---:|---:|---:|---|
| controls | negative controls and stress cases | ok: controls and stress cases: all as expected | 191 | 227 | 1924 | `8e51e89` |
| trap-store | stores after traps and exits, live instances, against Node and wasmtime | ok: 16 cases (11 instance, 5 WASI), 77 steps: all of direct, cps, node, wasmtime agree and every stated expectation holds | 4 | 4 | 44 | `8e51e89` |
| spec | official core suite, direct-style interpreter | ok: files 260  commands 65529  pass 27177  fail 0  skip 38352   (12s) | 13 | 28 | 523 | `8e51e89` |
| spec-cps | official core suite, the semantics itself (CPS) | ok: files 260  commands 65529  pass 27177  fail 0  skip 38352   (12s) | 12 | 28 | 520 | `8e51e89` |
| dev | campaign-1 corpus, dev split | ok: ALL THREE              1133  100.00% | 283 | 723 | 2157 | `8e51e89` |
| heldout | campaign-1 corpus, held-out split (regression set) | ok: ALL THREE               228  100.00% | 71 | 186 | 1875 | `8e51e89` |
| fuzz | generated programs | ok: ALL THREE              1348  100.00% | 462 | 1226 | 2421 | `8e51e89` |
| wild | third-party binaries | ok: (see log) | 329 | 416 | 3762 | `001737b` (uncommitted changes) |
| floats-dev | floats track, dev split | ok: ALL THREE              1049  100.00% | 190 | 416 | 2335 | `8e51e89` |
| floats-heldout | floats track, held-out split (touched before) | ok: ALL THREE               266  100.00% | 43 | 97 | 1842 | `8e51e89` |
| summaries-dev | stack-free summaries, dev split | ok: all                    355      1251      594      43        9  110/265   call to an import 1, calls a function without summary 15, indirect call 18, loop 549, more than 64 paths 1, recursion 64 | 955 | 1630 | 3040 | `001737b` (uncommitted changes) |
| summaries-heldout | stack-free summaries, held-out split (touched before) | ok: all                     85       235       78      21        7   10/50    calls a function without summary 5, loop 145 | 234 | 377 | 1913 | `001737b` (uncommitted changes) |
| wasi-dev | WASI track, dev split | **FAILED:** agree with both runtimes   290  99.32% / ALL THREE                  290  99.32% | 3915 | 7256 | 4026 | `001737b` (uncommitted changes) |
| wasi-divergent | WASI programs on which the reference runtimes disagree | ok: (see log) | 1 | 0 | 43 | `001737b` (uncommitted changes) |

Steps: 14, failed: 1.  Total wall time 6703 s (1.9 h), total CPU time 12616 s, largest process over all steps 4026 MB.
