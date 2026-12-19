### Campaign 2 at a glance

Every number below is a count of items for which the kernel accepted the certificate and,
where there is a reference, the model agreed with it. Every certificate, frame contract,
summary and property counted here depends only on `propext`, `Classical.choice` and
`Quot.sound`, except the properties marked "with `bv_decide`", which are counted apart
and never as kernel only. No proof uses `sorry` (an admitted theorem carries `sorryAx` and
counts as not proved; negative control `equiv-state-sorry-not-counted`).

| Axis | Target | Achieved | Where |
|---|---|---|---|
| A module of a megabyte certified | 1 MB | `brotli-wasm` (1,056,860 bytes, third party) and two generated modules of 1.28 and 1.29 MB (514,004 and 519,087 instructions, every item agreeing with V8) @@AX_MB@@ | C |
| f32 / f64 | every instruction and conversion | every f32/f64 instruction and conversion of the core spec, NaN choice as a host parameter; floats track 1,049 / 1,049 dev and 266 / 266 held-out | B |
| Official core test suite | pass it | 27,177 commands pass and 0 fail in both interpreters (38,352 outside the claimed feature set, skipped with a reason); 27,590 / 0 on the linking semantics | A, G |
| Benchmark items | at least 10,000 | @@AX_ITEMS@@ | all |
| Automatic properties | frame contract, trap-freedom, termination bound, equivalence of builds | frame contracts for 1,250 of 1,251 dev functions; exact trap condition and termination bound for 621 of 621 loop-free functions; @@AX_EQ@@ | E |
| WASI | a model of preview 1 | WASI preview 1 model, 32 of 46 functions; dev 292 / 292, held-out first touch 58 / 62, official `wasi-testsuite` first touch 72 / 72 certified and 40 / 72 agreeing with both runtimes | F |
| Linked modules | linking semantics and certificates | linking semantics, link certificates, multi-module track dev 253 / 261 and held-out 73 / 73 | G |
| Rust | a Rust track | `rust` 995 / 995 dev and 230 / 230 held-out; `rustwasi` 407 / 408 dev and 105 / 105 held-out; 11 third-party Rust binaries 3,205 / 3,205 functions certified | H |
| Use | stable CLI, tutorial, CI | one command line with exit statuses, a tutorial replayed in CI, CI on every push | I |
