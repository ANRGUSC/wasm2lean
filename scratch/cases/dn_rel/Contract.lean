import CC2Lean
open CC2Lean
namespace K
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [a, b], [] => let x := a.toNat; let n := b.toNat; decide (n <= 20 && x < n)
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, o.regions with
  | [a, b], [] => let x := a.toNat; let n := b.toNat; o.ret.toNat == (n - x)
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[7, 9], []⟩, by decide⟩
end K
