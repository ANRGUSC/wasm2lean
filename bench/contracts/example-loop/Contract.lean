import CC2Lean
open CC2Lean
namespace Relay
/-- Two regions of 256 bytes. -/
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [], [dst, src] => dst.length == 256 && src.length == 256
  | _, _ => false
/-- Afterwards `dst` holds the bytes of `src`, `src` is as before, and the result is 0. -/
def post (i : In) (o : Out) : Bool := match i.regions, o.regions with
  | [_, src], [dst', src'] => dst' == src && src' == src && o.ret.toNat == 0
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
set_option maxRecDepth 8000 in
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[], [List.replicate 256 0, List.replicate 256 7]⟩, by decide⟩
end Relay
