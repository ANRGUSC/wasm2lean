import Wasm2Lean
open Wasm2Lean
namespace T
def c2 : Instrs := .localGet 2 ;; .localGet 0 ;; .irelop .w32 .geS ;; .brIf 1 ;; .localGet 1 ;; .localGet 2 ;; .ibinop .w32 .add ;; .localSet 1 ;; .localGet 2 ;; .i32Const 1#32 ;; .ibinop .w32 .add ;; .localSet 2 ;; .br 0 ;; .nil
def c1 : Instrs := .loop .empty c2 ;; .nil
def c0_1 : Instrs := .localGet 1 ;; .nil
def c0 : Instrs := .block .empty c1 ;; c0_1
def module : Module := { types := [⟨[.i32],[.i32]⟩], imports := [], funcs := [⟨0, [.i32,.i32], c0⟩], tables := [], mems := [], globals := [], exports := [], start := none, elems := [], datas := [], dataCount := none }

def f0 (host : Host) (fuel : Nat) (mem : Mem) (a0 : BitVec 32) : FRes := invoke host fuel module 0 [.i32 a0] ⟨mem, []⟩
def K0 : Res → FRes := finishK 1
def K1 (host : Host) (fuel : Nat) : Res → FRes := blockK 0 [] (seqK (fun c => execK (mkEnv module host fuel) c0_1 c K0) K0)
def h (host : Host) (fuel : Nat) (lf : Nat) (mem : Mem) (l0 l1 l2 : BitVec 32) : FRes :=
  loopK (fun c k => execK (mkEnv module host fuel) c2 c k) 0 0 [] (seqK (fun c => execK (mkEnv module host fuel) .nil c (K1 host fuel)) (K1 host fuel)) lf ⟨[], [.i32 l0, .i32 l1, .i32 l2], ⟨mem, []⟩⟩
def n1 (host : Host) (fuel : Nat) (mem : Mem) (l0 l1 l2 : BitVec 32) : FRes := execK (mkEnv module host fuel) c0_1 ⟨[], [.i32 l0,.i32 l1,.i32 l2], ⟨mem, []⟩⟩ K0

theorem f0_eq (host : Host) (fuel : Nat) (mem : Mem) (a0 : BitVec 32) : f0 host (fuel+1) mem a0 = h host fuel fuel mem a0 0#32 0#32 := by kernel_rfl
theorem h_zero (host : Host) (fuel : Nat) (mem : Mem) (l0 l1 l2 : BitVec 32) : h host fuel 0 mem l0 l1 l2 = .oof := by kernel_rfl
theorem h_succ (host : Host) (fuel lf : Nat) (mem : Mem) (l0 l1 l2 : BitVec 32) : h host fuel (lf+1) mem l0 l1 l2 = if I32.ofBool (l0.sle l2) = 0#32 then h host fuel lf mem l0 (l1 + l2) (l2 + 1#32) else n1 host fuel mem l0 l1 l2 := by kernel_rfl
theorem n1_eq (host : Host) (fuel : Nat) (mem : Mem) (l0 l1 l2 : BitVec 32) : n1 host fuel mem l0 l1 l2 = .ok [.i32 l1] ⟨mem, []⟩ := by kernel_rfl
-- negative control: must fail
theorem bad (host : Host) (fuel : Nat) (mem : Mem) (l0 l1 l2 : BitVec 32) : n1 host fuel mem l0 l1 l2 = .ok [.i32 l2] ⟨mem, []⟩ := by kernel_rfl
#print axioms h_succ
end T
