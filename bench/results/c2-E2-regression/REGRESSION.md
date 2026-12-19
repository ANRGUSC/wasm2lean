# Regression `c2-E2`

One row per step of `bench/regress.py`.  Wall and CPU time are those of the whole step;
"largest process" is the largest resident set of any single process the step started.

| step | what | result | wall s | CPU s | largest process MB | commit |
|---|---|---|---:|---:|---:|---|
| props-dev | push-button properties and build equivalence, dev split | ok: frame contract (theorem fN.frame, checked with the module): 1250 of 1251 (99.9%) / proved equivalent: 1018 of 1060 (96.0%)  (kernel only 732, with bv_decide 286) / proved equivalent on the whole state (FRes.state: also the memory outside the stack frames and the globals, after a return, a trap or an exit): 761 of 1060 (71.8%)  (kernel only 584, with bv_decide 177; under a data-segment hypothesis 8 | 4161 | 7749 | 5854 | `28477bc` |

Steps: 1, failed: 0.  Total wall time 4161 s (1.2 h), total CPU time 7749 s, largest process over all steps 5854 MB.
