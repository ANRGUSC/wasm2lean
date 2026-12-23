# Campaign 5 locale helper: local semantic-execution checkpoint

The exact canonical guest binary used for this candidate has SHA-256
`316191156f08cebc9c0f3e1046a5e1163a316a17fc9810c0db82f19ee7f95fa0`.
The generator `guest_locale660_lean.py` at commit `8e4bdec` has SHA-256
`3fbe9fac66664146ffed07aae58813c7e87055badde31fea5eedc3533c0012bf`.

**Checked locally:** all 35 supplemental lift modules, 20 path-definition
shards, and all 144 execution-proof shards (parts 0 through 143) of the
incrementally repaired canonical candidate. The final Lean check printed:

```text
CatLocale660ProofPart143.run0 {σ : Type} (host : Wasm2Lean.Host σ) (m : Wasm2Lean.Mem) (w : Wasm2Lean.World σ)
  (hi : host.indirect = none) (h : CatLocale660Paths.t0.Valid m) :
  Coreutils.f660 host 92 m w 1047792#32 0#32 1048192#32 1047928#32 1624688#32 3#32 =
    Wasm2Lean.FRes.ok []
      { mem := CatLocale660Paths.t0.effect m, globals := [Wasm2Lean.Value.i32 1047792#32, Wasm2Lean.Value.i32 0#32],
        world := w }
'CatLocale660ProofPart143.run0' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Part 141 required abstraction of a concrete 3076-step child path before
specializing to the actual checked callee. Parts 142–143 use parametric
semantic-path composition and abstract child paths, retaining exactly the
original paths and lifted equations. The fixes are emitted by the current
generator. The incremental local artifacts used the same transformations;
this is not evidence that a fresh end-to-end hosted regeneration has passed.

**Still pending:** only data parts 0 through 35 of 166 have locally checked.
Part 36 was killed by resource pressure during concurrent checking, not
reported as a Lean logical failure. The actual final memory certificate
`CatLocale660Data.verified`, final projected output tied to that certificate,
and `CatLocale660.run_model` / `run_stable` have not checked as a complete
chain. Thus the theorem above establishes guest execution **conditional on
the explicit valid-path premise**. It is not a complete unconditional proof
of canonical cat execution.

The candidate all-mode harness first audits this conditional execution,
then checks every data shard, the complete data theorem, and final
axiom audits. A failure of any remaining part must remain visible.
