import Wasm2Lean.Contract.Auto
open Lean Meta Elab Tactic Wasm2Lean.Contract.Lp
/-- a tariff: 3 a step up to five, then 20 and 1 for each more -/
def tariff (k : Nat) : Nat := if k < 5 then 3 * k else 20 + (k - 5)
elab "lastly" : tactic => do
  let g ← getMainGoal
  g.withContext do
    Rounds.envRef.set (some (← getEnv))
    let mut s ← getSimpTheorems
    for n in [``Bool.and_eq_true, ``beq_iff_eq, ``decide_eq_true_eq, ``Nat.div_div_eq_div_mul] do s ← s.addConst n
    s ← s.addDeclToUnfold ``tariff
    let c ← Simp.mkContext (config := { failIfUnchanged := false }) (simpTheorems := #[s]) (congrTheorems := ← getSimpCongrTheorems)
    Rounds.last { simp := c, procs := #[← Simp.getSimprocs], defs := #[``tariff], say := fun m => logInfo m } g
    replaceMainGoal []
example (b : Nat → BitVec 8) (w r p t z : Nat) (hw : Nm w ((b 0).toNat + 256 * (b 1).toNat + 65536 * (b 2).toNat + 16777216 * (b 3).toNat) 4294967295)
   (hp : Nm p (w * 8) 34359738360) (ht : Nm t (p / 4294967296) 7) (hz : Nm z (tab 1591200085268890368 t) 255) :
   (z % 2 ^ 32 % 2 ^ 64 == tariff (8 * w / 2 ^ 32)) = true := by lastly
example (b : Nat → BitVec 8) (w r p t z : Nat) (hw : Nm w ((b 0).toNat + 256 * (b 1).toNat + 65536 * (b 2).toNat + 16777216 * (b 3).toNat) 4294967295)
   (hp : Nm p (w * 8) 34359738360) (ht : Nm t (p / 4294967296) 7) (hz : Nm z (tab 1591200085268890368 t) 255) :
   (BitVec.ofNat 64 (z % 2 ^ 32)).toNat = tariff (8 * w / 2 ^ 32) := by lastly
