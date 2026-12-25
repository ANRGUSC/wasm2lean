/- Derive caller locale and command seeds from the final proved path model
   and the checked preserved regions. No concrete caller observations assumed. -/
import CatLocaleInputProof
import CatCommandEntryProof
import CatLocaleTailDescriptor
open Wasm2Lean CatByteTrace
namespace CatLocaleOutputProof
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option Elab.async false
def residualRanges : CatGrowingUntouched.Ranges :=
  [(1047800,1047820),(1047856,1047865),(1047868,1047876),(1048288,1048380),
   (1623456,1623464),(1623652,1623656),(1623952,1623956),(1624796,1624800)]
private theorem support (xs : Snapshot) (i v : Nat) (h : xs.get i = some v) :
    ∃ p ∈ xs, p.1 ≤ i ∧ i < p.1+p.2.1 := by
  induction xs with
  | nil => simp [Snapshot.get] at h
  | cons p xs ih =>
    rcases p with ⟨a,n,w⟩
    simp only [Snapshot.get,put] at h
    split at h
    · exact ⟨(a,n,w), by simp, by assumption⟩
    · obtain ⟨q,hq,hr⟩ := ih h
      exact ⟨q,by simp [hq],hr⟩
private theorem covers (p : Nat × Nat × Nat) (h : p ∈ CatLocaleTailSeed.residual) :
    ∃ q ∈ residualRanges, q.1 ≤ p.1 ∧ p.1+p.2.1 ≤ q.2 := by
  simp only [CatLocaleTailSeed.residual,List.mem_cons,List.mem_nil_iff,or_false] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · subst p; exact ⟨(1047800,1047820), by decide, by decide, by decide⟩
  · subst p; exact ⟨(1047800,1047820), by decide, by decide, by decide⟩
  · subst p; exact ⟨(1047856,1047865), by decide, by decide, by decide⟩
  · subst p; exact ⟨(1047868,1047876), by decide, by decide, by decide⟩
  · subst p; exact ⟨(1048288,1048380), by decide, by decide, by decide⟩
  · subst p; exact ⟨(1048288,1048380), by decide, by decide, by decide⟩
  · subst p; exact ⟨(1048288,1048380), by decide, by decide, by decide⟩
  · subst p; exact ⟨(1048288,1048380), by decide, by decide, by decide⟩
  · subst p; exact ⟨(1048288,1048380), by decide, by decide, by decide⟩
  · subst p; exact ⟨(1048288,1048380), by decide, by decide, by decide⟩
  · subst p; exact ⟨(1623456,1623464), by decide, by decide, by decide⟩
  · subst p; exact ⟨(1623652,1623656), by decide, by decide, by decide⟩
  · subst p; exact ⟨(1623952,1623956), by decide, by decide, by decide⟩
  · subst p; exact ⟨(1624796,1624800), by decide, by decide, by decide⟩
theorem residual (stdin : List UInt8) (p : CatGrowingTrace.Path)
    (rs : CatGrowingUntouched.Ranges) (sub : ∀ x ∈ residualRanges, x ∈ rs)
    (ok : CatGrowingUntouched.check rs p = true) :
    Models (p.effect (CatLocale660Seed.before stdin)) CatLocaleTailSeed.residual.get := by
  apply CatLocaleTailSeed.preserve _ _ _ (CatLocaleTailDescriptor.residualModel stdin)
  intro a v hv
  obtain ⟨x,hx,l,h⟩ := support _ _ _ hv
  obtain ⟨q,hq,lo,hi⟩ := covers x hx
  exact CatGrowingUntouched.sound rs p a ok ⟨q,sub q hq,by omega,by omega⟩
theorem known (m : Mem) (h : Models m CatCommandModeledTransferCore.known.get) :
    Models m CatLocaleTailSeed.known.get := by
  exact CatLocaleTailSeed.project _ _ _ h (by kernel_rfl)
#print axioms residual
#print axioms known
end CatLocaleOutputProof
