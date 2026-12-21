import LeanExport.Basic

/-! Export *every* safe declaration in each audited namespace, plus its full
dependency closure. Use the pinned toolchain's own exporter, with an explicit
list of roots so unrelated Lean tooling does not consume checker memory.
The expected theorem counts come from the separately compiled kernel audit. -/

open Lean

def main (args : List String) : IO Unit := do
  let mod :: specs := args | throw <| IO.userError "missing module"
  if specs.isEmpty then throw <| IO.userError "missing namespace counts"
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := mod.toName }] {}
  let mut counts : NameMap (Nat × Nat) := {}
  for spec in specs do
    let [ns, count] := spec.splitOn "=" | throw <| IO.userError s!"bad count {spec}"
    let some expected := count.toNat? | throw <| IO.userError s!"bad count {spec}"
    let name := ns.toName
    if name != name.getRoot || counts.contains name || expected == 0 then
      throw <| IO.userError s!"expected a unique top-level namespace and positive count: {spec}"
    counts := counts.insert name (expected, 0)
  let mut roots : List Name := []
  for (c, info) in env.constants do
    let ns := c.getRoot
    if let some (expected, found) := counts.find? ns then
      -- The compiler also generates partial _unsafe_rec implementations for
      -- total recursive definitions. Never request those as proof roots.
      -- dumpEnv still traverses every dependency of all selected declarations.
      if info.isUnsafe || info.isPartial then continue
      match info with
      | .axiomInfo _ => throw <| IO.userError s!"axiom in replay namespace: {c}"
      | .thmInfo _ => counts := counts.insert ns (expected, found + 1)
      | _ => pure ()
      roots := c :: roots
  for (ns, expected, found) in counts do
    if found != expected then
      throw <| IO.userError s!"expected {expected} theorems in {ns}, found {found}"
  LeanExport.dumpEnv env (some roots)
