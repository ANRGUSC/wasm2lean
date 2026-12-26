import CatCommand

open Wasm2Lean Wasm2Lean.Wasi CatArgvColdIntegration CatDefaultArguments
open CatDefaultFlow CatDefaultReturn CatStdinDrain CatCommand
namespace CatBudget
set_option maxRecDepth 30000
set_option maxHeartbeats 900000

private theorem stable {σ : Type} {host : Host σ} {lo hi i : Nat}
    {args vs : List Value} {st out : Store σ}
    (le : lo ≤ hi) (ok : invoke host lo Coreutils.module i args st = .ok vs out) :
    invoke host hi Coreutils.module i args st = .ok vs out := by
  rw [← Fuel.invoke_stable _ _ _ _ _ _ _ le (by rw [ok]; nofun)]
  exact ok

def localeAt {σ : Type} {host : Host σ} {lo hi : Nat} {a b : Mem} {w v : World σ}
    (le : lo ≤ hi) (h : CatLocale.Inputs host lo a b w v) :
    CatLocale.Inputs host hi a b w v :=
  let inc := Nat.add_le_add_right le 11
  { h with
    f43_n4_3 := stable inc h.f43_n4_3
    f147_n9_0 := stable inc h.f147_n9_0
    f455_n29_0 := stable inc h.f455_n29_0
    f455_n35_0 := stable inc h.f455_n35_0
    f660_n36_8 := stable inc h.f660_n36_8 }

def appletAt {strict : Bool} {nan : NanChoice} {lo hi : Nat} {a b : Mem}
    {stdin : List UInt8} {events : List Event} (le : lo ≤ hi)
    (h : CatAppletPrefix.Inputs strict nan lo a b stdin events) :
    CatAppletPrefix.Inputs strict nan hi a b stdin events :=
  let inc := Nat.add_le_add_right le 11
  { h with
    compareFuel := Nat.le_trans h.compareFuel le
    callCommand := stable inc h.callCommand
    callParsed := stable inc h.callParsed
    callParsedMatches := stable inc h.callParsedMatches }

/-- A single startup depth suffices for every larger command budget.
    Only the drain loop needs depth proportional to the input. -/
theorem conditional_io (strict : Bool) (nan : NanChoice)
    (stdin : List UInt8) (mem m : Mem)
    (locale : CatLocale.Inputs (Wasi.host Coreutils.module nan strict) 81 (CatFound.found stdin) mem (argWorld stdin)
      ⟨catInitial stdin, prior stdin⟩)
    (applet : CatAppletPrefix.Inputs strict nan 81 (dispatch mem) m stdin (prior stdin))
    (writer : Writer m 1024#32 1668400#32)
    (exitStatus : m.load32 1623968 = some 0#32)
    (layout : CatHeap.Layout m)
    (budget : Nat) (enough : max 97 ((stdin.length + 65535) / 65536 + 6) ≤ budget) :
    ∃ finalMem events, CatExport.command Coreutils.bytes strict nan budget stdin =
      some (.ok [] ⟨finalMem, [.i32 1048576#32, .i32 0#32],
        ⟨{catInitial stdin with stdin := [], stdout := stdin}, events⟩⟩) := by
  have le : 81 ≤ budget - 16 := by omega
  exact CatCommand.conditional_io strict nan (budget - 16) stdin mem m
    (localeAt le locale) (appletAt le applet) writer exitStatus layout
    (by omega) budget (by omega)

#print axioms conditional_io
end CatBudget
