import CC2Lean
open CC2Lean
namespace Crc8
/-- one step of the division by x^8 + x^2 + x + 1, highest bit first -/
def step (c : BitVec 8) : BitVec 8 := if c.msb then (c <<< 1) ^^^ 0x07#8 else c <<< 1
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [c, b], [] => c.toNat < 256 && b.toNat < 256
  | _, _ => false
/-- the function returns the remainder after eight steps -/
def post (i : In) (o : Out) : Bool := match i.scalars with
  | [c, b] => o.ret == (Nat.repeat step 8 (c.truncate 8 ^^^ b.truncate 8)).zeroExtend 64
  | _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[0xFF, 0x31], []⟩, by decide⟩
end Crc8
