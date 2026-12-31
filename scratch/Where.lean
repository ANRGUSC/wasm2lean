/-
  Where.lean SYSROOT LIB OUT: for a proof file that `wasm2lean prove contract` has written to OUT, the kernel checks every theorem of the
  module `Proof` on its own, and for one that it refuses the output names the place: which argument of which theorem or constructor has the
  wrong type, and the head symbols of the type that was wanted and of the one that was given.  Names only, no terms.  For debugging: the
  separate check (`CheckContract.lean`) only says "wrong type".
-/
import Lean
open Lean

def headName (e : Expr) : String :=
  match e.consumeMData.getAppFn.consumeMData with
  | .const n _ => toString n
  | .fvar _ => "a variable"
  | .bvar _ => "a bound variable"
  | .lam .. => "a function"
  | .forallE .. => "an arrow"
  | .sort .. => "a sort"
  | .lit _ => "a literal"
  | .proj s i _ => s!"field {i} of {s}"
  | _ => "another term"

/-- the head of a statement; for an equation the heads of both sides, and of their first two arguments -/
def shape (e : Expr) : String :=
  let e := e.consumeMData
  let side (a : Expr) : String :=
    let args := a.consumeMData.getAppArgs
    s!"{headName a}/{a.consumeMData.getAppNumArgs}" ++ (if args.size ≥ 2 then s!" [{headName args[args.size - 2]!}, {headName args[args.size - 1]!}]" else "")
  if e.isAppOfArity ``Eq 3 then s!"{headName e.getAppArgs[0]!}: {side e.getAppArgs[1]!} = {side e.getAppArgs[2]!}" else side e

def main (args : List String) : IO UInt32 := do
  let [sys, lib, out] := args | (do IO.eprintln "Where SYSROOT LIB OUT"; return 2)
  searchPathRef.set [sys, lib, out]
  let env ← importModules #[{ module := `Proof }] {}
  let (d, _) ← readModuleData (← findOLean `Proof)
  let mut bad := 0
  for c in d.constants do
    let .thmInfo t := c | continue
    match Kernel.check env {} t.value with
    | .ok ty =>
      match Kernel.isDefEq env {} ty t.type with
      | .ok true => IO.println s!"theorem {c.name}: accepted"
      | _ =>
        bad := bad + 1
        IO.println s!"theorem {c.name}: REFUSED, its proof proves another statement"
    | .error (.appTypeMismatch _ _ e fnType argType) =>
      bad := bad + 1
      let want := match fnType with
        | .forallE _ dom _ _ => shape dom
        | _ => "?"
      IO.println s!"theorem {c.name}: REFUSED at argument {e.getAppNumArgs} of {headName e}: wanted {want}; got {shape argType}"
    | .error (.unknownConstant _ n) => bad := bad + 1; IO.println s!"theorem {c.name}: REFUSED, unknown constant {n}"
    | .error (.declTypeMismatch ..) => bad := bad + 1; IO.println s!"theorem {c.name}: REFUSED, declaration type"
    | .error .deterministicTimeout | .error .excessiveMemory | .error .deepRecursion | .error .interrupted =>
      bad := bad + 1; IO.println s!"theorem {c.name}: REFUSED, a limit"
    | .error _ => bad := bad + 1; IO.println s!"theorem {c.name}: REFUSED for another reason"
  return if bad == 0 then 0 else 1
