/- The unique f18 host transition, expressed with the exact t81 path
   effect used in the command data certificate. This lemma does not
   assert that f18 reaches the call. -/
import CatCommandConstructionPaths
import CatCommandFdstat

open Wasm2Lean Coreutils CatStartupCopy CatCommandConstructionPaths
namespace CatCommandProbe
set_option maxRecDepth 100000
set_option maxHeartbeats 300000
set_option Elab.async false

def Probe {σ : Type} (host : Host σ) (w wc : World σ) : Prop :=
  ∀ (m : Mem), m.size = 1703936 →
    f774 host 90 m w 980928#32 0#32 1#32 980936#32 =
      .ok [.i32 0#32] ⟨t81.effect m, [.i32 980928#32, .i32 0#32], wc⟩

theorem call (strict : Bool) (nan : NanChoice) (stdin : List UInt8)
    (prior : List Event) (m : Mem) (fit : m.size = 1703936) :
    Probe (Wasi.host Coreutils.module nan strict) ⟨Wasi.catInitial stdin,prior⟩
      ⟨Wasi.catInitial stdin, ⟨.imp 6,[.i32 1#32,.i32 980936#32],m.pages,some [.i32 0#32]⟩ :: prior⟩ := by
  intro n hn
  have pages : n.pages = m.pages := by
    change n.size / Mem.pageSize = m.size / Mem.pageSize
    rw [hn,fit]
  have ok := CatCommandFdstat.call strict nan stdin prior n 89 (by omega)
  rw [pages] at ok
  exact ok

#print axioms call
end CatCommandProbe
