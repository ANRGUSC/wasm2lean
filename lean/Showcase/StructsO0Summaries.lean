import Wasm2Lean
import Showcase.StructsO0
open Wasm2Lean
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option linter.all false
set_option autoImplicit false
namespace StructsO0

set_option allowUnsafeReducibility true in
attribute [local reducible] Wasm2Lean.Tuple Wasm2Lean.ValType.denote

set_option maxHeartbeats 4000000 in
w2l_summary f1.sx {σ : Type} (host : Host σ) (fuel : Nat) (mem : Mem) (w : World σ) (g0 : BitVec 32) (g1 : BitVec 32) (a0 : BitVec 32) (hsp : 16 ≤ g0.toNat) (hmem : g0.toNat ≤ mem.size) :
    f1 host (fuel + 1) mem w g0 g1 a0 around g0 (g0.toNat - 16) g0.toNat := by
  w2l_sf [f1.eq_succ, f1.n0.eq, f1.n1.eq, f1.n2.eq]
set_option maxHeartbeats 4000000 in
w2l_summary f1.callsx {α : Type} {σ : Type} (host : Host σ) (fuel : Nat) (mem : Mem) (w : World σ) (g0 : BitVec 32) (g1 : BitVec 32) (a0 : BitVec 32) (k : BitVec 32 × Unit → Mem → BitVec 32 × BitVec 32 × Unit → World σ → α) (t : Store σ → α) (x : BitVec 32 → Store σ → α) (o i u : α) (hsp : 16 ≤ g0.toNat) (hmem : g0.toNat ≤ mem.size) :
    callRetK [.i32] [.i32, .i32] (f1 host (fuel + 1) mem w g0 g1 a0) k t x o i u around g0 (g0.toNat - 16) g0.toNat := by
  w2l_call [f1.sx]
set_option maxHeartbeats 4000000 in
w2l_summary f1.stackfree {σ : Type} (host : Host σ) (fuel : Nat) (mem : Mem) (w : World σ) (g0 : BitVec 32) (g1 : BitVec 32) (a0 : BitVec 32) (hsp : 16 ≤ g0.toNat) (hmem : g0.toNat ≤ mem.size) :
    FRes.view (g0.toNat - 16) g0.toNat (f1 host (fuel + 1) mem w g0 g1 a0) around g0 (g0.toNat - 16) g0.toNat avoiding g0 := by
  w2l_view [f1.sx]

set_option maxHeartbeats 4000000 in
w2l_summary f0.sx {σ : Type} (host : Host σ) (fuel : Nat) (mem : Mem) (w : World σ) (g0 : BitVec 32) (g1 : BitVec 32) (a0 : BitVec 32) (a1 : BitVec 32) (hsp : 32 ≤ g0.toNat) (hmem : g0.toNat ≤ mem.size) :
    f0 host (fuel + 2) mem w g0 g1 a0 a1 around g0 (g0.toNat - 32) g0.toNat := by
  w2l_sf [f0.eq_succ, f0.n0.eq, ↓f1.callsx]
set_option maxHeartbeats 4000000 in
w2l_summary f0.stackfree {σ : Type} (host : Host σ) (fuel : Nat) (mem : Mem) (w : World σ) (g0 : BitVec 32) (g1 : BitVec 32) (a0 : BitVec 32) (a1 : BitVec 32) (hsp : 32 ≤ g0.toNat) (hmem : g0.toNat ≤ mem.size) :
    FRes.view (g0.toNat - 32) g0.toNat (f0 host (fuel + 2) mem w g0 g1 a0 a1) around g0 (g0.toNat - 32) g0.toNat avoiding g0 := by
  w2l_view [f0.sx]

set_option maxHeartbeats 4000000 in
w2l_summary f3.sx {σ : Type} (host : Host σ) (fuel : Nat) (mem : Mem) (w : World σ) (g0 : BitVec 32) (g1 : BitVec 32) (a0 : BitVec 32) (a1 : BitVec 32) (hsp : 16 ≤ g0.toNat) (hmem : g0.toNat ≤ mem.size) :
    f3 host (fuel + 1) mem w g0 g1 a0 a1 around g0 (g0.toNat - 16) g0.toNat := by
  w2l_sf [f3.eq_succ, f3.n0.eq]
set_option maxHeartbeats 4000000 in
w2l_summary f3.stackfree {σ : Type} (host : Host σ) (fuel : Nat) (mem : Mem) (w : World σ) (g0 : BitVec 32) (g1 : BitVec 32) (a0 : BitVec 32) (a1 : BitVec 32) (hsp : 16 ≤ g0.toNat) (hmem : g0.toNat ≤ mem.size) :
    FRes.view (g0.toNat - 16) g0.toNat (f3 host (fuel + 1) mem w g0 g1 a0 a1) around g0 (g0.toNat - 16) g0.toNat avoiding g0 := by
  w2l_view [f3.sx]

end StructsO0
