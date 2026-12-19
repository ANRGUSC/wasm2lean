# Regression `c2-F2`

One row per step of `bench/regress.py`.  Wall and CPU time are those of the whole step;
"largest process" is the largest resident set of any single process the step started.

| step | what | result | wall s | CPU s | largest process MB | commit |
|---|---|---|---:|---:|---:|---|
| controls | negative controls and stress cases | ok: controls and stress cases: all as expected | 181 | 204 | 1920 | `80bef6b` |
| trap-store | stores after traps and exits, live instances, against Node and wasmtime | ok: 16 cases (11 instance, 5 WASI), 77 steps: all of direct, cps, node, wasmtime agree and every stated expectation holds | 4 | 4 | 44 | `d0d3302` |
| inplace | stores on a memory of 257 pages are written in place (time and memory) | ok: in-place writes on a memory of 257 pages: all as expected | 3 | 3 | 180 | `d0d3302` |
| spec | official core suite, direct-style interpreter | ok: files 260  commands 65529  pass 27177  fail 0  skip 38352   (11s) | 11 | 25 | 522 | `d0d3302` |
| spec-cps | official core suite, the semantics itself (CPS) | ok: files 260  commands 65529  pass 27177  fail 0  skip 38352   (12s) | 12 | 27 | 520 | `d0d3302` |
| dev | campaign-1 corpus, dev split | ok: ALL THREE              1133  100.00% | 255 | 679 | 2027 | `d0d3302` |
| heldout | campaign-1 corpus, held-out split (regression set) | ok: ALL THREE               228  100.00% | 61 | 163 | 1860 | `d0d3302` |
| fuzz | generated programs | ok: ALL THREE              1348  100.00% | 487 | 1299 | 2414 | `d0d3302` |
| wild | third-party binaries | ok: (see log) | 328 | 429 | 3758 | `d0d3302` (uncommitted changes) |
| floats-dev | floats track, dev split | ok: ALL THREE              1049  100.00% | 197 | 439 | 2331 | `d0d3302` |
| floats-heldout | floats track, held-out split (touched before) | ok: ALL THREE               266  100.00% | 42 | 97 | 1834 | `d0d3302` |
| floats-ood | floats, out of distribution (touched before) | ok: (see log) | 1257 | 2486 | 3660 | `1ec2143` |
| summaries-dev | stack-free summaries, dev split | ok: all                    355      1251      595      43        8  110/265   call to an import 1, calls a function without summary 15, indirect call 18, loop 549, more than 64 paths 1, recursion 64 | 897 | 1741 | 3369 | `80bef6b` |
| summaries-heldout | stack-free summaries, held-out split (touched before) | ok: all                     85       235       78      21        7   10/50    calls a function without summary 5, loop 145 | 209 | 405 | 1906 | `80bef6b` |
| wasi-dev | WASI track, dev split | ok: agree with both runtimes   292  100.00% / ALL THREE                  292  100.00% | 3265 | 6187 | 4044 | `d0d3302` (uncommitted changes) |
| wasi-heldout | WASI track, held-out split | **FAILED:** agree with both runtimes    58  93.55% / ALL THREE                   58  93.55% | 600 | 1178 | 3716 | `bf55f1e` |
| wasi-ood | WASI, the official wasi-testsuite (out of distribution) | ok: agree with both runtimes    40  55.56% / ALL THREE                   40  55.56% | 3710 | 7200 | 3300 | `80bef6b` |
| wasi-divergent | WASI programs on which the reference runtimes disagree | ok: (see log) | 0 | 0 | 43 | `d0d3302` (uncommitted changes) |

Steps: 18, failed: 1.  Total wall time 11522 s (3.2 h), total CPU time 22567 s, largest process over all steps 4044 MB.
