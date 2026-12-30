/-
  Wasm2Lean.Contract.Claim — the proved statement as an expression, for the prover and for the separate check.
-/
import Wasm2Lean.Contract.Refuted
import Lean.ToExpr
open Lean
namespace Wasm2Lean.Contract

deriving instance ToExpr for PK
deriving instance ToExpr for Assume

/-- `pre` and `post` of `C.contract` as functions of scalars and regions -/
def prePostE (C : Name) : Expr × Expr :=
  let bs := mkConst ``Bs
  let lbs := mkApp (mkConst ``List [0]) bs
  let bv64 := mkApp (mkConst ``BitVec) (mkNatLit 64)
  let lx := mkApp (mkConst ``List [0]) bv64
  let cE := mkConst (C ++ `contract)
  let inE := mkApp2 (mkConst `CC2Lean.In.mk) (.bvar 1) (.bvar 0)
  let pre := mkLambda `xs .default lx <| mkLambda `rs .default lbs <| mkApp2 (mkConst `CC2Lean.Contract.pre) cE inE
  let post := mkLambda `xs .default lx <| mkLambda `rs .default lbs <| mkLambda `r .default bv64 <| mkLambda `rs' .default lbs <|
    mkApp3 (mkConst `CC2Lean.Contract.post) cE (mkApp2 (mkConst `CC2Lean.In.mk) (.bvar 3) (.bvar 2)) (mkApp2 (mkConst `CC2Lean.Out.mk) (.bvar 1) (.bvar 0))
  (pre, post)

/-- the statement for `M`, `C.contract` and the exported function with these name bytes; the command
    `meet_contract` proves it, and `Check.lean` compares the proved type with it -/
def fulfilledE (M C : Name) (name : List Nat) (f hb : Nat) (A : Assume) (own : List (Nat × Nat)) (pk : List PK) (ret : Option Nat) : Expr :=
  let (pre, post) := prePostE C
  mkAppN (mkConst ``Fulfilled) #[mkConst (M ++ `bytes), mkConst (M ++ `module), toExpr name, toExpr f, toExpr hb, toExpr A, toExpr own, toExpr pk, toExpr ret, pre, post]

/-- the statement of a refutation for the same; the command `refute_contract` proves it, and `Check.lean` compares the proved type with it -/
def refutedE (M C : Name) (name : List Nat) (f hb : Nat) (pk : List PK) (ret : Option Nat) : Expr :=
  let (pre, post) := prePostE C
  mkAppN (mkConst ``Refuted) #[mkConst (M ++ `bytes), mkConst (M ++ `module), toExpr name, toExpr f, toExpr hb, toExpr pk, toExpr ret, pre, post]

/-- the stronger statement for the same, a wrong result: `C.breaks` -/
def breaksE (M C : Name) (name : List Nat) (f hb : Nat) (pk : List PK) (ret : Option Nat) : Expr :=
  mkAppN (mkConst ``Breaks) (refutedE M C name f hb pk ret).getAppArgs

end Wasm2Lean.Contract
