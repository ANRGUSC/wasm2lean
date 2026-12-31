import CC2Lean
open CC2Lean
namespace Touch
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [key], [] => key.toNat < 2^32
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, o.regions with
  | [key], [] => o.ret.toNat == key.toNat / 8
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[3], []⟩, by decide⟩
end Touch
