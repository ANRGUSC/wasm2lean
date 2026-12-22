import KernelReceiptMain

/-! A small independent tag-4 decoder. Decode the actual receipt bytes before using
Vesper's original arithmetic checker and soundness theorem. This avoids depending
on definitional reduction of Lean's String and JSON parsers. -/
namespace VesperInstances
open Vesper.CertificateTheory

def word (bytes : List Nat) : Option (Nat × List Nat) :=
  match bytes with
  | a::b::c::d::e::f::g::h::xs =>
    some (a + 256*(b + 256*(c + 256*(d + 256*(e + 256*(f + 256*(g + 256*h)))))), xs)
  | _ => none

def weight (xs : List Nat) : Option Int := do
  guard (!xs.isEmpty)
  let n ← xs.foldlM (fun n x => do
    guard (48 ≤ x && x ≤ 57)
    pure (n*10 + (x-48))) (0 : Nat)
  pure (Int.ofNat n)

def weights : Nat → List Nat → Option (List Int)
  | 0, xs => if xs.isEmpty then some [] else none
  | n+1, xs => do
    let (len, tail) ← word xs
    guard (len ≤ tail.length)
    let w ← weight (tail.take len)
    return w :: (← weights n (tail.drop len))

def replay (key receipt : ByteArray) (rows : List Row) : Bool := Id.run do
  let raw := receipt.data.toList.map UInt8.toNat
  if key.size != 32 || raw.take 32 != key.data.toList.map UInt8.toNat then return false
  let 4 :: body := raw.drop 32 | return false
  let some (size, payload) := word body | return false
  if size != payload.length then return false
  let some (n, data) := word payload | return false
  if n != rows.length then return false
  let some ws := weights rows.length data | return false
  return checkInteger rows ws (List.replicate rows.length 1)

theorem replay_sound {key receipt : ByteArray} {rows : List Row}
    (ok : replay key receipt rows = true) :
    ¬ ∃ x : Point, ∀ r ∈ rows, r.Holds x := by
  unfold replay at ok
  simp only [Id.run, pure] at ok
  repeat' first | split at ok | contradiction
  exact fun ⟨x, hx⟩ => checkInteger_sound ok x hx

#print axioms replay_sound
end VesperInstances
