/-
  Uses.lean SYSROOT LIB OUT: which theorems of the run for all lengths (namespace `Wasm2Lean.Contract.Lp`) the proof file in OUT uses,
  and in how many of its theorems each.  Names and numbers only.
-/
import Lean
open Lean

def main (args : List String) : IO UInt32 := do
  let [sys, lib, out] := args | (do IO.eprintln "Uses SYSROOT LIB OUT"; return 2)
  searchPathRef.set [sys, lib, out]
  let _env ← importModules #[{ module := `Proof }] {}
  let (d, _) ← readModuleData (← findOLean `Proof)
  let mut count : Std.HashMap Name Nat := {}
  let mut thms := 0
  for c in d.constants do
    let .thmInfo t := c | continue
    thms := thms + 1
    count := t.value.foldConsts count fun n m => if (`Wasm2Lean.Contract.Lp).isPrefixOf n then m.insert n (m.getD n 0 + 1) else m
  IO.println s!"theorems {thms}"
  for (n, k) in count.toArray.qsort (fun a b => a.1.toString < b.1.toString) do
    IO.println s!"rule {n} {k}"
  return 0
