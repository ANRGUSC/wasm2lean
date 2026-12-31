import CC2Lean
open CC2Lean
namespace K
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [a], [] => let x := a.toNat; decide (x < 4294967296)
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, o.regions with
  | [a], [] => let x := a.toNat; o.ret.toNat == (if x < 4608 then (if x / 1024 % 2 == 1 then (if x == 1500 then 0 else (x / 64 + x % 8)) else 5) else 9)
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[7], []⟩, by decide⟩
end K
