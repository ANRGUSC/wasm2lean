import CC2Lean
open CC2Lean
namespace Clamp
/-- One byte `top` and a region of four bytes. -/
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [_], [b] => b.length == 4
  | _, _ => false
/-- Afterwards every byte is the smaller of itself and `top`; the result counts the bytes above `top`. -/
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions, o.regions with
  | [top], [b], [b'] =>
    let t := top.setWidth 8
    b' == b.map (fun x => if t < x then t else x) && o.ret.toNat == b.countP (fun x => t < x)
  | _, _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[9], [[1, 9, 10, 200]]⟩, by decide⟩
end Clamp
