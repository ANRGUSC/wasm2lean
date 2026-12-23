/- Compose the exact locale/dispatch projection, static and preserved
   entry model, and checked f18 execution. No f18 execution is assumed. -/
import CatCommandModeledTransfer
import CatCommandEntryFrame
import CatCommandExecution
open Wasm2Lean CatByteTrace
namespace CatCommandEntryProof
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option Elab.async false
private theorem moveSize (r : CatLocale.Room) (d s n : Nat)
    (hs : s+n ≤ 1638400) (hd : d+n ≤ 1638400) :
    (r.move d s n hs hd).mem.size = r.mem.size := by
  rw [CatLocale.Room.move, Mem.size_copied _ _ _ _ (Nat.le_trans hs r.fit) (Nat.le_trans hd r.fit)]
theorem entrySize (stdin : List UInt8) (late45 : CatLocale.Room) :
    (CatCommandEntryFrame.entry stdin late45).size = late45.mem.size := by
  simp only [CatCommandEntryFrame.entry, CatCommand.dispatch, CatDispatchAllocation.reserved,
    CatLocaleDrop.result, CatLocaleDrop.release, CatHeapTrace.Trace.effect,
    CatDefaultFlow.dispatchMemory, CatStartupPrefix.size_word, Mem.size_write32,
    CatLocale.Frames.snap, CatLocale.Frames.timeline, moveSize, CatLocale.Room.put32,
    CatLocale.Room.put64, Mem.size_write64, CatLocaleAlloc.size49]
  rfl
theorem seed (stdin : List UInt8) (late45 : CatLocale.Room)
    (fit : 1703936 ≤ late45.mem.size)
    (known : Models late45.mem CatCommandModeledTransferCore.known.get)
    (residual : Models late45.mem CatLocaleTailSeed.residual.get)
    (frame : ∀ i, CatCommandEntryFrame.region i →
      late45.mem.byte i = (CatLocale660Seed.before stdin).byte i) :
    Models (CatCommandEntryFrame.entry stdin late45) CatCommandConstructionData.snapshot0.get := by
  have ⟨static, rest⟩ := CatCommandEntryFrame.atEntry stdin late45 frame
  exact CatCommandSeedParts.assemble _
    (CatCommandModeledTransfer.transfer stdin late45 fit known residual) static rest
theorem execute (strict : Bool) (nan : NanChoice) (stdin : List UInt8)
    (prior : List Event) (late45 : CatLocale.Room)
    (fit : late45.mem.size = 1703936)
    (known : Models late45.mem CatCommandModeledTransferCore.known.get)
    (residual : Models late45.mem CatLocaleTailSeed.residual.get)
    (frame : ∀ i, CatCommandEntryFrame.region i →
      late45.mem.byte i = (CatLocale660Seed.before stdin).byte i) :
    Coreutils.f18 (Wasi.host Coreutils.module nan strict) 92
      (CatCommandEntryFrame.entry stdin late45) ⟨Wasi.catInitial stdin,prior⟩ 982368#32 0#32 982688#32 =
      .ok [] ⟨CatCommandConstructionData.t0.effect (CatCommandEntryFrame.entry stdin late45),
        [.i32 982368#32,.i32 0#32],
        ⟨Wasi.catInitial stdin,⟨.imp 6,[.i32 1#32,.i32 980936#32],
          (CatCommandEntryFrame.entry stdin late45).pages,some [.i32 0#32]⟩ :: prior⟩⟩ := by
  exact CatCommandExecution.run_model strict nan stdin prior _
    ((entrySize stdin late45).trans fit) (seed stdin late45 (Nat.le_of_eq fit.symm) known residual frame)
#print axioms entrySize
#print axioms seed
#print axioms execute
end CatCommandEntryProof
