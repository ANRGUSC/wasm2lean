/- Lift the checked command metadata and parser/cleanup seed into the
   exact applet caller proof. The seed is a separate derived theorem. -/
import CatAppletCommandFacts
import CatAppletEntryFacts
open Wasm2Lean CatByteTrace
namespace CatAppletReduced
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option Elab.async false
abbrev start := CatCommandEntryFrame.entry
abbrev command := CatCommandParserEntry.command
abbrev output (stdin : List UInt8) (late45 : CatLocale.Room) :=
  CatAppletDownstream.pre (command stdin late45)

noncomputable def reduced (strict : Bool) (nan : NanChoice) (stdin : List UInt8)
    (late45 : CatLocale.Room) (fit : late45.mem.size = 1703936)
    (known : Models late45.mem CatCommandModeledTransferCore.known.get)
    (residual : Models late45.mem CatLocaleTailSeed.residual.get)
    (frame : ∀ i, CatCommandEntryFrame.region i →
      late45.mem.byte i = (CatLocale660Seed.before stdin).byte i)
    (h : CatAppletParserBridge.Seed (command stdin late45)) :
    CatAppletParserBridge.Reduced strict nan 81 (start stdin late45) (output stdin late45) stdin (CatCommand.prior stdin) := by
  have hf : 1703936 ≤ late45.mem.size := Nat.le_of_eq fit.symm
  let m := command stdin late45
  let f := CatAppletCommandFacts.facts stdin late45 hf known residual frame
  exact {
    command := m
    seeds := h
    enough := Nat.le_refl _
    callCommand := CatCommandEntryProof.execute strict nan stdin (CatCommand.prior stdin) late45 fit known residual frame
    load1048532At0 := f.caller0
    load1048528At0 := f.caller1
    load1048524At0 := f.caller2
    load1048520At0 := f.caller3
    load1048516At0 := f.caller4
    load1048512At0 := f.caller5
    commandTop := f.top
    victimSize := f.victimSize
    victim := f.victim
    oldString := f.oldString
    oldLength := f.oldLength
    oldHeap := f.oldHeap
    commandTag := f.commandTag
    nameBytes := f.nameBytes
    sentinel := f.sentinel
    remaining := CatAppletEntryFacts.residualReads stdin late45 hf frame h
    post := rfl
  }
/-- The witness stored by the reduced caller is the exact command poststate. -/
theorem exactCommand (strict : Bool) (nan : NanChoice) (stdin : List UInt8)
    (late45 : CatLocale.Room) (fit : late45.mem.size = 1703936)
    (known : Models late45.mem CatCommandModeledTransferCore.known.get)
    (residual : Models late45.mem CatLocaleTailSeed.residual.get)
    (frame : ∀ i, CatCommandEntryFrame.region i →
      late45.mem.byte i = (CatLocale660Seed.before stdin).byte i)
    (h : CatAppletParserBridge.Seed (command stdin late45)) :
    (reduced strict nan stdin late45 fit known residual frame h).command = command stdin late45 := rfl
#print axioms exactCommand
#print axioms reduced
end CatAppletReduced
