# Regression `c2-E`

One row per step of `bench/regress.py`.  Wall and CPU time are those of the whole step;
"largest process" is the largest resident set of any single process the step started.

| step | what | result | wall s | CPU s | largest process MB | commit |
|---|---|---|---:|---:|---:|---|
| props-dev | push-button properties and build equivalence, dev split | ok: frame contract (theorem fN.frame, checked with the module): 1250 of 1251 (99.9%) / proved equivalent: 995 of 1060 (93.9%)  (kernel only 715, with bv_decide 280) | 3270 | 6296 | 5874 | `c92b04c` |

Steps: 1, failed: 0.  Total wall time 3270 s (0.9 h), total CPU time 6296 s, largest process over all steps 5874 MB.
