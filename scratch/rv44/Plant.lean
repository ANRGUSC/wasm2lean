import Lean
open Lean
/- Writes a copy of a compiled proof with one fault in an auxiliary theorem that the main theorem (indirectly) uses. -/
def isThm : ConstantInfo → Bool | .thmInfo _ => true | _ => false
unsafe def main (args : List String) : IO Unit := do
  let [path, src, dst, kind, id] := args | throw <| .userError "usage"
  searchPathRef.set ((path.splitOn ":").map System.FilePath.mk)
  let (d, _) ← readModuleData src
  let main := (Name.mkSimple id) ++ `fulfilled
  -- theorems of this file that another constant of this file uses
  let used : NameSet := d.constants.foldl (fun s c => c.getUsedConstantsAsSet.foldl (·.insert ·) s) {}
  let aux := d.constants.filter fun c => isThm c && used.contains c.name && c.name != main
  if aux.isEmpty then throw <| .userError "no auxiliary theorem"
  let v := aux[aux.size / 2]!
  -- another auxiliary theorem with another statement
  let some w := aux.find? fun c => c.name != v.name && c.type != v.type | throw <| .userError "only one"
  let .thmInfo ti := v | throw <| .userError "?"
  let .thmInfo wi := w | throw <| .userError "?"
  let some (.thmInfo mi) := d.constants.find? (·.name == main) | throw <| .userError "no main theorem"
  let put (n : Name) (c : ConstantInfo) : ModuleData := { d with constants := d.constants.map fun x => if x.name == n then c else x }
  let new : ModuleData ← match kind with
    | "none" => pure d
    | "drop" => pure { d with constants := d.constants.filter (·.name != v.name), constNames := d.constNames.filter (· != v.name) }
    | "rename" =>
      let n := v.name ++ `gone
      pure { (put v.name (.thmInfo { ti with name := n, all := [n] })) with constNames := d.constNames.map fun x => if x == v.name then n else x }
    | "type" => pure (put v.name (.thmInfo { ti with type := wi.type }))
    | "value" => pure (put v.name (.thmInfo { ti with value := wi.value }))
    | "sorry" => pure (put v.name (.thmInfo { ti with value := mkApp2 (mkConst ``sorryAx [0]) ti.type (mkConst ``Bool.false) }))
    | "axiom" => pure (put v.name (.axiomInfo { name := v.name, levelParams := ti.levelParams, type := ti.type, isUnsafe := false }))
    | _ => throw <| .userError "kind"
  let _ := mi
  saveModuleData dst `Proof new
  IO.println s!"{aux.size} auxiliary theorems, {kind}"
