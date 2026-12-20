# Regression `c2-H2`

One row per step of `bench/regress.py`.  Wall and CPU time are those of the whole step;
"largest process" is the largest resident set of any single process the step started.

| step | what | result | wall s | CPU s | largest process MB | commit |
|---|---|---|---:|---:|---:|---|
| controls | negative controls and stress cases | ok: controls and stress cases: all as expected | 399 | 412 | 1933 | `26d9c49` |
| trap-store | stores after traps and exits, live instances, against Node and wasmtime | ok: 27 cases (11 of one instance, 6 of several, 5 WASI, 5 WASI of several), 163 steps: all of direct, cps, link, link-cps, node, wasmtime agree and every stated expectation holds | 9 | 8 | 44 | `26d9c49` |
| inplace | stores on a memory of 257 pages are written in place (time and memory) | ok: in-place writes on a memory of 257 pages, growth by 4096 pages: all as expected | 4 | 4 | 655 | `26d9c49` |
| spec | official core suite, direct-style interpreter | ok: files 260  commands 65529  pass 27177  fail 0  skip 38352   (19s) | 19 | 27 | 502 | `26d9c49` |
| spec-cps | official core suite, the semantics itself (CPS) | ok: files 260  commands 65529  pass 27177  fail 0  skip 38352   (20s) | 20 | 28 | 512 | `26d9c49` |
| dev | campaign-1 corpus, dev split | ok: ALL THREE              1133  100.00% | 630 | 889 | 2051 | `26d9c49` |
| heldout | campaign-1 corpus, held-out split (regression set) | ok: ALL THREE               228  100.00% | 152 | 211 | 1887 | `26d9c49` |

Steps: 7, failed: 0.  Total wall time 1233 s (0.3 h), total CPU time 1580 s, largest process over all steps 2051 MB.
