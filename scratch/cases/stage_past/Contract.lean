import CC2Lean
open CC2Lean
namespace K
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [a], [] => let x := a.toNat; decide (x < 4294967296)
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, o.regions with
  | [a], [] => let x := a.toNat; o.ret.toNat == (if x < 8192 then (x % 32) / 4 + (x / 32) % 16 else 20)
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[7], []⟩, by decide⟩
end K
