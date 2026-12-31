import CC2Lean
open CC2Lean
namespace ctl_small
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [x], [] => x.toNat < 2^32
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, o.regions with
  | [x], [] => if x.toNat ≤ 47 then o.ret.toNat == x.toNat * (x.toNat + 5) else o.ret == 0xFFFFFFFF
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[3], []⟩, by decide⟩
end ctl_small
