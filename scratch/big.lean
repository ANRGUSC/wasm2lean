import Wasm2Lean.Contract.Refute
open Wasm2Lean Wasm2Lean.Contract
#print axioms bigLEF_eq
#print axioms bigLE_fast
theorem spans_eq (m : Module) : romSpans m = (romOf m).map (fun x => (x.1, x.2.1)) := by
  unfold romSpans romOf
  rw [List.map_filterMap]
  congr 1; funext d
  split <;> simp_all
#print axioms spans_eq
def rev (n : Nat) : List Nat := (List.range n).map fun i => (i * 37 + i / 256 + 1) % 256
#eval [0, 1, 1023, 1024, 1025, 2048, 2049, 4097, 65537].all fun n => bigLEfast (rev n) == (rev n).foldr (fun b r => b + 256 * r) 0
