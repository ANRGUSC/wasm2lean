/- The sole imported call in f18's observed default path, proved against
   the Preview 1 model independently of the proposed memory trace. -/
import Coreutils
import Showcase.WasiCatArguments
open Wasm2Lean Wasm2Lean.Wasi Coreutils
namespace CatCommandFdstat
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option Elab.async false

def stat (m : Mem) : Mem :=
  ((m.write64 980936 0#64).write64 980944 1073741823#64).write64 980952 1073741823#64

theorem statBytes (m : Mem) :
    writeBytes m 980936 (le 2 0 ++ le 2 0 ++ le 4 0 ++ le 8 allRights ++ le 8 allRights) = stat m := by
  have bytes : le 2 0 ++ le 2 0 ++ le 4 0 ++ le 8 allRights ++ le 8 allRights =
      ([0,0,0,0,0,0,0,0,255,255,255,63,0,0,0,0,255,255,255,63,0,0,0,0] : List UInt8) := by kernel_rfl
  rw [bytes]
  unfold stat Mem.write64 Mem.writeN writeBytes
  rfl

theorem stdout (strict : Bool) (nan : NanChoice) (stdin : List UInt8)
    (prior : List Event) (m : Mem) (g : List Value) (fit : 980960 ≤ m.size) :
    hostCall (Wasi.host Coreutils.module nan strict) 6 [.i32 1#32, .i32 980936#32]
      ⟨m, g, ⟨catInitial stdin, prior⟩⟩ =
      .ok [.i32 0#32] ⟨stat m, g, ⟨catInitial stdin,
        ⟨.imp 6, [.i32 1#32, .i32 980936#32], m.pages, some [.i32 0#32]⟩ :: prior⟩⟩ := by
  have imp : fnOf Coreutils.module 6 = some .fdFdstatGet := by kernel_rfl
  have h := cat_fdstat_stdio strict stdin m g 1#32 980936#32 (.inr rfl) fit
  simp only [hostCall, Wasi.host, imp, h, hostRes, BitVec.reduceToNat, statBytes]

private theorem entry {σ : Type} (host : Host σ) (fuel : Nat) (m : Mem) (w : World σ) :
    f774 host (fuel+1) m w 980928#32 0#32 1#32 980936#32 =
    callRetK [.i32] [.i32, .i32] (hostCall host 6 [.i32 1#32, .i32 980936#32]
      ⟨m, [.i32 980928#32, .i32 0#32], w⟩)
      (fun (r : BitVec 32 × Unit) (m' : Mem) (gs : BitVec 32 × BitVec 32 × Unit) (w' : World σ) =>
        .ok [.i32 (r.1 &&& 65535#32)] ⟨m', [.i32 gs.1, .i32 gs.2.1], w'⟩)
      (fun st => .trap st) (fun x st => .exit x st) .oof .invalid .unsupported := by
  kernel_exact (invoke_succ_at host fuel Coreutils.module 774 [.i32 1#32, .i32 980936#32]
    ⟨m, [.i32 980928#32, .i32 0#32], w⟩ ⟨4, [], f774.c0⟩
    749 11 funcs.tl69 (by kernel_rfl) funcs.at69 (by kernel_rfl) (by kernel_rfl))

theorem call (strict : Bool) (nan : NanChoice) (stdin : List UInt8)
    (prior : List Event) (m : Mem) (fuel : Nat) (fit : 980960 ≤ m.size) :
    f774 (Wasi.host Coreutils.module nan strict) (fuel+1) m
      ⟨catInitial stdin, prior⟩ 980928#32 0#32 1#32 980936#32 =
      .ok [.i32 0#32] ⟨stat m, [.i32 980928#32, .i32 0#32], ⟨catInitial stdin,
        ⟨.imp 6, [.i32 1#32, .i32 980936#32], m.pages, some [.i32 0#32]⟩ :: prior⟩⟩ := by
  rw [entry, stdout strict nan stdin prior m _ fit]
  rfl

#print axioms stdout
#print axioms call
end CatCommandFdstat
