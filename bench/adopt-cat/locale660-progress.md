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

## Finite-memory certificate replay checkpoint (December 23)

**Checked locally:** the first 60 of 166 logical Data parts, through part 59.
The earlier resource failure at part 36 was resolved by serial checking.
Part 57 isolated a second resource bottleneck: reduction of the exact
132-write prefix compaction over a large snapshot. The generic
`CatSnapshotCompactSplit.split_checked` lemma proves that exact compaction
can be decomposed into the compacted prefix and the filtered tail, preserving
ordered entries and the original `CatGrowingCheckpoint.compactPrefixTo`
certificate. The formerly failing part 57 has passed both the isolated split
and a freshly generated full proof. Parts 58 and 59 have also checked.
The new generator emits 733 physical modules across all 166 logical parts;
the explicit exact module inventory and predecessor chain are validated
before replay. No compaction result or snapshot equality is accepted from
Python alone.

The complete default guest composition `CatLocale660DataBridge.withData`
has kernel-checked with only the specified complete Data certificate as
its premise (plus sufficient fuel in the modeled host). All 75 sparse
projection modules also checked. The final theorem consumes the actual
`CatLocale660Data.verified` directly at the shared final state. No guest
call, memory observation, I/O outcome, or branch choice is assumed.

**Still pending:** the remaining Data parts, including the final shared
snapshot, `CatLocale660Data.verified`, final canonical theorem and independent
Nanoda replay. The candidate harness must check all of these without
admissions, and current-head CI must pass before a production release.
Neither the conditional semantic theorem nor these partial local checkpoints
constitute an unconditional canonical cat proof.
