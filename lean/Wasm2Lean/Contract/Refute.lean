/-
  Wasm2Lean.Contract.Refute — the proof that a function breaks its contract, from one input.

  `refute_contract` runs the function on the given input in the symbolic executor.  All of the input is known, so the run has one
  path and ends in one state.  The kernel repeats the run (`runF`, as for every case of `prove_contract`) and computes the
  contract's `post` on the outcome, which must be false.  `breaks` (in `Refuted.lean`) makes `C.breaks` of that, and `C.refuted` follows.
  The search for the input is somebody else's work; nothing here is trusted, and the separate check judges the theorem.
-/
import Wasm2Lean.Contract.Auto
open Lean Meta Elab
namespace Wasm2Lean.Contract

/-- `refute_contract T M "file" f hb [params] ret C "export" [scalars] [[bytes of region 0], …]`: proves `C.breaks` and `C.refuted`,
    the statements `Breaks` and `Refuted` for the exported function with index `f` of the lifted module `M` and the contract `C.contract`, by the run on this
    input.  `+unchecked` (for tests of the separate check) states the theorem without computing `pre` and `post` in this process. -/
syntax (name := refuteContract) "refute_contract " ident ident str num num term:max term:max ident str term:max term:max (" +verbose")? (" +unchecked")? : command

/-- how many times the executor may go round one loop, and how deep calls may nest; a bound, not a cost -/
def refuteFuel : Nat := 1000000

unsafe def runRefute (t0 : Nat) (A : Assume) (need : IO.Ref (Option (Option Nat))) (T M C : Name) (file : String) (f hb : Nat)
    (pkS retS xsS rsS : Syntax) (exp : String) (verbose unchecked : Bool) : TermElabM Unit := do
  let pk ← Term.evalTerm (List PK) (toTypeExpr (List PK)) pkS
  let ret ← Term.evalTerm (Option Nat) (toTypeExpr (Option Nat)) retS
  let xsV ← Term.evalTerm (List Nat) (toTypeExpr (List Nat)) xsS
  let rsV ← Term.evalTerm (List (List Nat)) (toTypeExpr (List (List Nat))) rsS
  let some m := decode ((← IO.FS.readBinFile file).toList.map (·.toNat)) | throwError "the file does not decode"
  unless rsV.all (·.all (· < 256)) do throwError "a byte of the input is above 255"
  let mE := mkConst (M ++ `module)
  let bv64 := mkApp (mkConst ``BitVec) (mkNatLit 64)
  let lbs := mkApp (mkConst ``List [0]) (mkConst ``Bs)
  let lx := mkApp (mkConst ``List [0]) bv64
  let (pre, post) := prePostE C
  -- the contract with `post` negated: what the run has to show at its end
  let npost := mkLambda `xs .default lx <| mkLambda `rs .default lbs <| mkLambda `r .default bv64 <| mkLambda `rs' .default lbs <|
    mkApp (mkConst ``Bool.not) (mkApp4 post (.bvar 3) (.bvar 2) (.bvar 1) (.bvar 0)).headBeta
  let xsE := listE bv64 (xsV.map fun n => mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit n))
  let rsE := listE (mkConst ``Bs) (rsV.map fun r => listE b8T (r.map b8))
  let rom := romA A m
  let romT := toTypeExpr (List (Nat × Nat × Nat))
  let romE ← addDefn (T ++ `rom) romT (toExpr rom)
  let romP ← addThm (T ++ `rom_eq) (mkApp3 (mkConst ``Eq [1]) romT romE (mkApp2 (mkConst ``romA) (toExpr A) mE)) (mkApp2 (mkConst ``Eq.refl [1]) romT romE)
  let datStmt ← Term.elabTerm (← `(($(mkIdent (M ++ `module)).datas.all fun d => d.bytes.all fun x => Nat.blt x 256) = true)) none
  let datP ← addThm (T ++ `data_bytes) (← instantiateMVars datStmt) eqReflB
  let hc ← addThm (T ++ `data_ok) (mkBTrue (mkApp2 (mkConst ``datChk) mE (toExpr hb))) eqReflB
  env0Ref.set (← getEnv)
  Truth.envRef.set (← getEnv)
  let cnt ← IO.mkRef 0
  let own ← IO.mkRef []
  let notes ← IO.mkRef #[]
  let cache ← IO.mkRef {}
  let gen ← IO.mkRef {}
  let tms ← IO.mkRef {}
  let tmax := t0 + (match (← IO.getEnv "W2L_TMAX") with | some s => s.toNat! | none => 280) * 1000
  let J : Job := { name := T, mE := mE, romE := romE, romP := romP, datP := datP, m := m, rom := romOf m, spans := romSpans m, f := f, hb := hb, A := A, need := need, pk := pk, ret := ret, post := npost, fuel := refuteFuel, unf := #[], cnt := cnt, own := own, tmax := tmax, verbose := verbose, notes := notes, cache := cache, gen := gen, tms := tms, closed := true, unchecked := unchecked }
  -- the input is admitted: it meets `pre`, the scalars fit, and the regions fit into a memory
  let pT := mkApp2 (mkConst ``Prod [0,0]) (mkConst ``Nat) (mkConst ``Nat)
  let ownM ← mkFreshExprMVar (mkApp (mkConst ``List [0]) pT)
  let name := exp.toUTF8.toList.map (·.toNat)
  let args := (refutedE M C name f hb pk ret).getAppArgs
  let head := mkAppN (mkConst ``breaks) (args ++ #[toExpr A, ownM, mkConst (M ++ `decode_eq),
    mkApp2 (mkConst ``Eq.refl [1]) (mkApp (mkConst ``Option [0]) (mkConst ``Nat)) (mkApp (mkConst ``Option.none [0]) (mkConst ``Nat)), eqReflB, xsE, rsE, hc])
  let .forallE _ inT _ _ ← inferType head | throwError "breaks"
  let some (_, inB, _) := inT.eq? | throwError "breaks"
  unless unchecked || (← kdefeq inB (mkConst ``Bool.true)) do
    throwError "the input is not admitted: it does not meet the precondition, a scalar does not fit its type, or the kernel cannot compute the precondition"
  let hin ← addThm (T ++ `input_ok) inT eqReflB
  -- the run: every scalar and every byte of the regions has its value
  let mut fix := []
  for (n, j) in xsV.zipIdx do fix := (svar j, n) :: fix
  for (r, k) in rsV.zipIdx do
    for (y, i) in r.zipIdx do fix := (bvar (k+1) i, y) :: fix
  let L : Lay := ⟨hb, rsV.map (·.length), rom, fix, A.glo, false, false⟩
  let tree := runC ⟨m, L, false, feas { rng := [], maxBr := 4 }⟩ pk J.fuel f (.auto 0 [])
  checkNeed J tree
  if let (n, _) :: _ := tree.bads then
    throwError "the run does not return in the model (code {n}): it traps, runs out of the bound, uses an instruction or an address that the executor does not follow, or depends on more than the input"
  let g ← mkFreshExprSyntheticOpaqueMVar (mkAppN (mkConst ``Res) #[mE, toExpr f, toExpr hb, toExpr A, ownM, toExpr pk, toExpr ret, npost, xsE, rsE])
  finish J g.mvarId! L tree
  ownM.mvarId!.assign (toExpr (← J.own.get))
  let run ← instantiateMVars g
  let pf ← instantiateMVars (mkApp2 head hin run)
  if pf.hasMVar then throwError "open parts are left"
  let wrong ← addThm (C ++ `breaks) (breaksE M C name f hb pk ret) pf
  discard <| addThm (C ++ `refuted) (refutedE M C name f hb pk ret) (mkAppN (mkConst ``Breaks.refuted) (args.push wrong))
  if verbose then for n in ← J.notes.get do IO.println s!"note {n}"
  logInfo m!"refuted {C}: the run on the given input returns and breaks the postcondition, {(← IO.monoMsNow) - t0} ms before the kernel is done"

@[command_elab refuteContract] unsafe def elabRefuteContract : Command.CommandElab := fun stx => do
  match stx with
  | `(refute_contract $T $M $file $f $hb $pk $ret $C $e $xs $rs $[+verbose%$v]? $[+unchecked%$u]?) =>
    -- as `prove_contract`: first for any start values; each one that the run turns out to need becomes an assumption of the run
    let t0 ← IO.monoMsNow
    let mut A : Assume := ⟨[], false⟩
    let st ← get
    for _ in [0:20] do
      let need ← IO.mkRef none
      try
        let later := (← IO.getEnv "W2L_LATER").isSome
        Command.liftTermElabM <| withOptions (fun o => if later then debug.skipKernelTC.set o true else o) <|
          runRefute t0 A need T.getId M.getId C.getId file.getString f.getNat hb.getNat pk ret xs rs e.getString v.isSome u.isSome
        return
      catch e =>
        match ← need.get with
        | none => throw e
        | some n =>
          set st
          A := match n with | some i => { A with glo := i :: A.glo } | none => { A with dat := true }
    throwError "too many globals"
  | _ => throwUnsupportedSyntax

end Wasm2Lean.Contract
