import CC2Lean
open CC2Lean
namespace K
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [a], [] => let x := a.toNat; decide (x < 4294967296)
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, o.regions with
  | [a], [] => let x := a.toNat; o.ret.toNat == (if x < 20 then [0,0,0,1,2,3,5,7,9,11,14,17,20,24,28,32,36,41,46,51].getD x 0 else 9)
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[7], []⟩, by decide⟩
end K
