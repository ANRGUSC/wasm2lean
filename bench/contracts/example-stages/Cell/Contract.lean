import CC2Lean
open CC2Lean
namespace Cell
/-- What is drawn in a column of a line of the map.  Lines 96 to 103 have a pond (200) in columns 40 to 89.  Every 64 columns begin with a hedge, one
    column longer every 8 lines, and it is of another kind every 32 lines.  The rest is meadow, of four kinds from left to right. -/
def drawn (line column : Nat) : Nat :=
  if line / 8 = 12 ∧ 40 ≤ column ∧ column < 90 then 200 else
  if column % 64 < line / 8 then line / 32 else 10 + column / 128
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [place], [] => place.toNat < 2^32
  | _, _ => false
/-- a place is 512 times the line, plus the column; there are 192 lines, and 99 stands for what is below them -/
def post (i : In) (o : Out) : Bool := match i.scalars, o.regions with
  | [place], [] => o.ret.toNat == if place.toNat < 98304 then drawn (place.toNat / 512) (place.toNat % 512) else 99
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[1024], []⟩, by decide⟩
end Cell
