/- Exact compiled shutdown helper for the initialized-preopen path. -/
import Coreutils
open Wasm2Lean
namespace CatClose

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option linter.all false

theorem import_close : Wasi.fnOf Coreutils.module 5 = some .fdClose := by kernel_rfl

theorem preopens_already_ready {σ : Type} (host : Host σ) (fuel : Nat)
    (m : Mem) (w : World σ) (sp g1 : BitVec 32) (flag : BitVec 8)
    (hl : m.load8 1624008 = some flag)
    (ready : I32.isZero ((BitVec.setWidth 32 flag) &&& 1#32) = false) :
    Coreutils.f790 host (fuel+1) m w sp g1 = .ok [] ⟨m, [.i32 sp, .i32 g1], w⟩ := by
  rw [Coreutils.f790.eq_succ, Coreutils.f790.n0.eq]
  simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.zero_add, hl, optK, ready,
    Bool.cond_false, Coreutils.f790.n1.eq, BitVec.sub_add_cancel]

theorem wasi_close (strict : Bool) (nan : NanChoice) (fuel : Nat) (m : Mem)
    (s : Wasi.State) (trace : List Event) (sp g1 fd : BitVec 32) (entry : Wasi.Fd)
    (openFd : Wasi.getFd s fd.toNat = some entry) :
    Coreutils.f773 (Wasi.host Coreutils.module nan strict) (fuel+1) m ⟨s, trace⟩ sp g1 fd =
    .ok [.i32 0#32] ⟨m, [.i32 sp, .i32 g1],
      ⟨Wasi.setFd s fd.toNat none, ⟨.imp 5, [.i32 fd], m.pages, some [.i32 0#32]⟩ :: trace⟩⟩ := by
  rw [Coreutils.f773.eq_succ, Coreutils.f773.n0.eq]
  simp only [hostCall, Wasi.host, import_close, Wasi.hcall, Wasi.access, Wasi.call, Wasi.fdClose,
    openFd, Wasi.Access.ok, Wasi.covered, Wasi.ESUCCESS, Wasi.applyWrites, List.all_nil, List.foldl_nil,
    Bool.and_true, Bool.and_false, Bool.cond_false, ↓reduceIte, callRetK, decodeTuple, decodeVal, BitVec.zero_and]
  rfl

/-- A valid close removes the descriptor while leaving data memory and stdout
    unchanged. This does not establish how startup initialized the flag. -/
theorem posix_close_ready (strict : Bool) (nan : NanChoice) (fuel : Nat) (m : Mem)
    (s : Wasi.State) (trace : List Event) (sp g1 fd : BitVec 32) (entry : Wasi.Fd) (flag : BitVec 8)
    (openFd : Wasi.getFd s fd.toNat = some entry)
    (hl : m.load8 1624008 = some flag)
    (ready : I32.isZero ((BitVec.setWidth 32 flag) &&& 1#32) = false) :
    Coreutils.f770 (Wasi.host Coreutils.module nan strict) ((fuel+1)+1) m ⟨s, trace⟩ sp g1 fd =
    .ok [.i32 0#32] ⟨m, [.i32 sp, .i32 g1],
      ⟨Wasi.setFd s fd.toNat none, ⟨.imp 5, [.i32 fd], m.pages, some [.i32 0#32]⟩ :: trace⟩⟩ := by
  rw [Coreutils.f770.eq_succ, Coreutils.f770.n0.eq,
    preopens_already_ready _ _ _ _ _ _ flag hl ready]
  simp only [callRetK, decodeTuple, decodeVal]
  rw [wasi_close strict nan fuel m s trace sp g1 fd entry openFd]
  simp only [callRetK, decodeTuple, decodeVal, I32.isZero_eq, BitVec.reduceBEq, Bool.cond_true]

#print axioms preopens_already_ready
#print axioms wasi_close
#print axioms posix_close_ready
/-- If libc has finished preopen setup and stdin is live, the exact EOF
    continuation closes fd 0 and re-enters the outer input-list loop. -/
theorem eof_close_to_outer_loop (strict : Bool) (nan : NanChoice) (fuel lf0 : Nat)
    (m : Mem) (s : Wasi.State) (trace : List Event) (sp g1 : BitVec 32)
    (l1 : BitVec 32) (l2 : BitVec 32) (l3 : BitVec 32) (l4 : BitVec 32) (l5 : BitVec 32) (l7 : BitVec 32) (l8 : BitVec 32) (l9 : BitVec 32) (l11 : BitVec 64) (l12 : BitVec 32) (l13 : BitVec 32) (l14 : BitVec 32) (l15 : BitVec 32) (l16 : BitVec 64) (l17 : BitVec 32) (l18 : BitVec 32) (l19 : BitVec 32) (l20 : BitVec 64) (l21 : BitVec 64) (l22 : BitVec 64) (l23 : BitVec 64) (l24 : BitVec 64) (l25 : BitVec 32) (l26 : BitVec 32) (l27 : BitVec 32) (l28 : BitVec 64) (l29 : BitVec 32) (l30 : BitVec 64) (l31 : BitVec 32) (l32 : BitVec 32) (l33 : BitVec 32) (l34 : BitVec 32) (l35 : BitVec 64) (l36 : BitVec 32) (l37 : BitVec 64)
    (entry : Wasi.Fd) (flag : BitVec 8) (openFd : Wasi.getFd s 0 = some entry)
    (hl : m.load8 1624008 = some flag)
    (ready : I32.isZero ((BitVec.setWidth 32 flag) &&& 1#32) = false) :
    Coreutils.f17.n254 (Wasi.host Coreutils.module nan strict) (fuel+1+1) lf0 m ⟨s,trace⟩ sp g1 4294967295#32 l1 l2 l3 l4 l5 0#32 l7 l8 l9 0#32 l11 l12 l13 l14 l15 l16 l17 l18 l19 l20 l21 l22 l23 l24 l25 l26 l27 l28 l29 l30 l31 l32 l33 l34 l35 l36 l37 =
    Coreutils.f17.n108 (Wasi.host Coreutils.module nan strict) (fuel+1+1) lf0 m ⟨Wasi.setFd s 0 none, ⟨.imp 5, [.i32 0#32], m.pages, some [.i32 0#32]⟩ :: trace⟩ sp g1 4294967295#32 l1 l2 l3 l4 l5 0#32 l7 l8 l9 0#32 l11 l12 l13 l14 l15 l16 l17 l18 l19 l20 l21 l22 l23 l24 l25 l26 l27 l28 l29 l30 l31 l32 l33 l34 l35 l36 l37 := by
  rw [Coreutils.f17.n254.eq, posix_close_ready strict nan fuel m s trace sp g1 0#32 entry flag openFd hl ready]
  simp only [callRetK, decodeTuple, decodeVal, Coreutils.f17.n208.eq, beq_self_eq_true, I32.ofBool,
    I32.isZero_eq, BitVec.reduceBEq, sealv_eq, Bool.cond_false, Bool.cond_true]
  rw [show (0#32).toNat = 0 from rfl]
#print axioms eof_close_to_outer_loop

/-- On the exact outer control, an exhausted input cursor and no buffered
    output take the cleanup branch. The startup/application must establish
    the cursor and buffered-output premises; this is not inferred from argv. -/
theorem outer_done_to_cleanup {σ : Type} (host : Host σ) (fuel lf0 : Nat)
    (mem : Mem) (w : World σ) (g0 g1 : BitVec 32) (l0 : BitVec 32) (l1 : BitVec 32) (l2 : BitVec 32) (l3 : BitVec 32) (l4 : BitVec 32) (l5 : BitVec 32) (l6 : BitVec 32) (l7 : BitVec 32) (l8 : BitVec 32) (l9 : BitVec 32) (l11 : BitVec 64) (l12 : BitVec 32) (l13 : BitVec 32) (l14 : BitVec 32) (l15 : BitVec 32) (l16 : BitVec 64) (l17 : BitVec 32) (l18 : BitVec 32) (l19 : BitVec 32) (l20 : BitVec 64) (l21 : BitVec 64) (l22 : BitVec 64) (l23 : BitVec 64) (l24 : BitVec 64) (l25 : BitVec 32) (l26 : BitVec 32) (l27 : BitVec 32) (l28 : BitVec 64) (l29 : BitVec 32) (l30 : BitVec 64) (l31 : BitVec 32) (l32 : BitVec 32) (l33 : BitVec 32) (l34 : BitVec 32) (l35 : BitVec 64) (l36 : BitVec 32) (l37 : BitVec 64) (l10 : BitVec 32)
    (noPending : l8 = l2) (finished : l3 = 0#32)
    (noBuffered : mem.load8 (l1.toNat+109) = some 0#8) :
    Coreutils.f17.n108 host (fuel+1) (lf0+1) mem w g0 g1 l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 l17 l18 l19 l20 l21 l22 l23 l24 l25 l26 l27 l28 l29 l30 l31 l32 l33 l34 l35 l36 l37 =
    Coreutils.f17.n130 host (fuel+1) mem w g0 g1 l0 l1 l2 l3 l4 l5 l8 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 l17 l18 l19 l20 l21 l22 l23 l24 l25 l26 l27 l28 l29 l30 l31 l32 l33 l34 l35 l36 l37 := by
  rw [Coreutils.f17.n108.eq_succ, finished, noPending]
  simp only [Coreutils.f17.n111.eq, Coreutils.f17.n114.eq_succ, Coreutils.f17.n119.eq,
    beq_self_eq_true, I32.ofBool, I32.isZero_eq, BitVec.reduceBEq, sealv_eq,
    Bool.cond_false, Bool.cond_true, noBuffered, optK, BitVec.setWidth_zero]
#print axioms outer_done_to_cleanup

end CatClose
