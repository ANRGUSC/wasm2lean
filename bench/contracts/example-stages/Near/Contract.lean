import CC2Lean
open CC2Lean
namespace Near
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [at', stop], [] => decide (at'.toNat < stop.toNat) && decide (stop.toNat ≤ 14)
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, o.regions with
  | [at', stop], [] => o.ret.toNat + at'.toNat == stop.toNat
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[3, 9], []⟩, by decide⟩
end Near
