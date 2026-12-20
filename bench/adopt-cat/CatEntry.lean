/- Concrete table targets in the canonical normalized uutils artifact.
   The applet selector's derivation from no-option argv is not assumed proved. -/
import Coreutils
open Wasm2Lean
namespace CatEntry

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option linter.all false

theorem table_static : Coreutils.module.staticTable = true := by kernel_rfl
theorem slot31 : tableLookup Coreutils.module.elems 31 = some 99 := by
  rw [tableLookup_eq]
  kernel_rfl
theorem slot96 : tableLookup Coreutils.module.elems 96 = some 17 := by
  rw [tableLookup_eq]
  kernel_rfl

theorem signature99 : Coreutils.module.funcType 99 = some ⟨[], [.i32]⟩ := by kernel_rfl
theorem signature17 : Coreutils.module.funcType 17 = some ⟨[.i32], [.i32]⟩ := by kernel_rfl
theorem notImported99 : ¬ 99 < Coreutils.module.nImportedFuncs := by
  have h : Coreutils.module.nImportedFuncs = 14 := by kernel_rfl
  rw [h]; decide
theorem notImported17 : ¬ 17 < Coreutils.module.nImportedFuncs := by
  have h : Coreutils.module.nImportedFuncs = 14 := by kernel_rfl
  rw [h]; decide

/-- Actual startup calls the Rust trampoline with the selector 31. This
    resolves its typed indirect call to the exact compiled coreutils main. -/
theorem main_slot (strict : Bool) (nan : NanChoice) (fuel : Nat) (st : Store Wasi.State) :
    callIndirectFn (mkEnv Coreutils.module (Wasi.host Coreutils.module nan strict) fuel)
      0 ⟨[], [.i32]⟩ 31#32 [] st =
    invoke (Wasi.host Coreutils.module nan strict) fuel Coreutils.module 99 [] st := by
  simp only [callIndirectFn, mkEnv, Wasi.host, table_static, slot31,
    signature99, callFn, notImported99, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
    Nat.not_lt_zero, Bool.false_eq_true, not_false_eq_true, false_or, ↓reduceIte]
  rfl

/-- The static applet table selects cat only when the dynamic caller supplies 96. -/
theorem applet_slot (strict : Bool) (nan : NanChoice) (fuel : Nat) (st : Store Wasi.State)
    (a : BitVec 32) :
    callIndirectFn (mkEnv Coreutils.module (Wasi.host Coreutils.module nan strict) fuel)
      0 ⟨[.i32], [.i32]⟩ 96#32 [.i32 a] st =
    invoke (Wasi.host Coreutils.module nan strict) fuel Coreutils.module 17 [.i32 a] st := by
  simp only [callIndirectFn, mkEnv, Wasi.host, table_static, slot96,
    signature17, callFn, notImported17, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
    Nat.not_lt_zero, Bool.false_eq_true, not_false_eq_true, false_or, ↓reduceIte]
  rfl

theorem trampoline_main (strict : Bool) (nan : NanChoice) (fuel : Nat)
    (m m' : Mem) (w w' : World Wasi.State) (g0 g1 g0' g1' result : BitVec 32)
    (hmain : invoke (Wasi.host Coreutils.module nan strict) fuel Coreutils.module 99 []
      ⟨m, [.i32 g0, .i32 g1], w⟩ = .ok [.i32 result] ⟨m', [.i32 g0', .i32 g1'], w'⟩) :
    Coreutils.f97 (Wasi.host Coreutils.module nan strict) (fuel+1) m w g0 g1 31#32 =
       .ok [.i32 result] ⟨m', [.i32 g0', .i32 g1'], w'⟩ := by
  rw [Coreutils.f97.eq_succ, Coreutils.f97.n0.eq, main_slot, hmain]
  rfl

#print axioms main_slot
#print axioms applet_slot
#print axioms trampoline_main

end CatEntry
