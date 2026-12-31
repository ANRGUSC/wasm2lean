import CC2Lean
open CC2Lean
namespace Side
def pre (i : In) : Bool := i.scalars.length == 1 && i.regions.length == 0
/-- A square with this side fits into the area, and the next larger one does not.  The table is not mentioned. -/
def post (i : In) (o : Out) : Bool := match i.scalars with
  | [area] =>
    let s := o.ret.toNat
    s * s ≤ area.toNat && area.toNat < (s + 1) * (s + 1)
  | _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[50], []⟩, by decide⟩
end Side
