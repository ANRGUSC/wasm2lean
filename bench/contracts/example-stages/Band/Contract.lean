import CC2Lean
open CC2Lean
namespace Band
/-- the calm stretches, first and last code -/
def calm : List (Nat × Nat) :=
  [(37, 90), (700, 700), (1023, 1300), (5000, 5119), (9001, 9002), (16384, 16511), (20000, 20777), (24000, 24500)]
/-- Calm codes have band 4.  The others have band 1 in the first codes of every 128, more of them the higher the code is, and band 2 after them.
    What is not a code from 0 to 24575 has band 6. -/
def band (code : Int) : Nat :=
  if code < 0 then 6 else
  if 24575 < code.toNat then 6 else
  if calm.any fun s => s.1 ≤ code.toNat && code.toNat ≤ s.2 then 4 else
  if code.toNat % 128 < code.toNat / 512 then 1 else 2
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [code], [] => code.toNat < 2^32
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, o.regions with
  | [code], [] => o.ret.toNat == band (code.truncate 32).toInt
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[1024], []⟩, by decide⟩
end Band
