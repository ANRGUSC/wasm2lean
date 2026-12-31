import CC2Lean
open CC2Lean
namespace ctl_small
/-- the argument as the signed number that it is -/
def signed (x : BitVec 64) : Int := (x.setWidth 32).toInt
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [x], [] => x.toNat < 2^32
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, o.regions with
  | [x], [] => if 0 ≤ signed x ∧ signed x ≤ 47 then o.ret.toNat == x.toNat * (x.toNat + 5) else o.ret == 0xFFFFFFFF
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[3], []⟩, by decide⟩
end ctl_small
