/- The observed canonical first runtime shutdown, including the real free call. -/
import Coreutils

open Wasm2Lean
namespace CatRuntimeShutdown
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option linter.all false

/-- Exact imported-effect analysis discharges frame preservation for a
    successful allocator release: no host calls, global changes, or growth.
    It makes no claim that arbitrary pointers return successfully. -/
theorem successful_release_frame {σ : Type} (host : Host σ) (noLinkedCalls : host.indirect = none)
    (fuel : Nat) (m : Mem) (w : World σ) (g1 ptr : BitVec 32) (st : Store σ)
    (released : Coreutils.f816 host fuel m w 1048544#32 g1 ptr = .ok [] st) :
    st.world = w ∧ st.globals = [.i32 1048544#32, .i32 g1] ∧ st.mem.size = m.size := by
  let before : Store σ := ⟨m, [.i32 1048544#32, .i32 g1], w⟩
  have sound := Coreutils.f816.frame host noLinkedCalls fuel [.i32 ptr] before
  change Frame.FSat (Frame.Eff.R Coreutils.effs.e16) before
    (Coreutils.f816 host fuel m w 1048544#32 g1 ptr) at sound
  rw [released] at sound
  change Coreutils.effs.e16.R before st at sound
  exact ⟨Frame.Eff.R_world rfl sound, Frame.Eff.R_globals rfl rfl sound,
    Frame.Eff.R_size rfl rfl sound⟩

#print axioms successful_release_frame
/-- Runtime bookkeeping after the allocator release returns. The call is
    modeled separately; stores and state predicates are all on guest memory. -/
theorem finish_shutdown {σ : Type} (host : Host σ) (fuel : Nat)
    (m m1 m3 m5 m6 m7 m8 m9 m10 : Mem) (w : World σ) (g1 : BitVec 32)
    (l0 l2 l6 l7 : BitVec 32) (l3 l4 l5 : BitVec 64)
    (dropBuffer : m.store64 1623708 4294967296#64 = some m1)
    (loadCounter : m1.load32 1623704 = some 4294967295#32)
    (setCounter : m1.store32 1623704 0#32 = some m3)
    (loadReaders : m3.load32 1623696 = some 1#32)
    (readersZero : m3.store32 1623696 0#32 = some m5)
    (dropFlag : m5.store8 1623720 0#8 = some m6)
    (dropSpare : m6.store32 1623716 0#32 = some m7)
    (clearOwner : m7.store64 1623688 0#64 = some m8)
    (unlock : m8.store8 1623700 0#8 = some m9)
    (mark : m9.store8 1623768 3#8 = some m10) :
    Coreutils.f127.n18 host fuel m w 1048544#32 g1 l0 1048544#32 l2 l3 l4 l5 l6 l7 =
      .ok [] ⟨m10, [.i32 1048560#32, .i32 g1], w⟩ := by
  rw [Coreutils.f127.n18.eq]
  simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.zero_add,
    dropBuffer, loadCounter, setCounter, loadReaders, readersZero, dropFlag, dropSpare,
    clearOwner, unlock, mark, optK, BitVec.reduceAdd, I32.isZero_eq, BitVec.reduceBEq,
    Bool.cond_true, Bool.cond_false, Coreutils.f127.n7.eq, Coreutils.f127.n4.eq,
    (show BitVec.setWidth 8 0#32 = 0#8 from rfl),
    (show BitVec.setWidth 8 3#32 = 3#8 from rfl)]

/-- The real nonempty cleanup buffer is passed to f816 before bookkeeping. -/
theorem real_release_call {σ : Type} (host : Host σ) (fuel : Nat)
    (m md : Mem) (w : World σ) (g1 : BitVec 32) (count ptr : BitVec 32)
    (l0 l2 l6 l7 : BitVec 32) (l3 l4 l5 : BitVec 64)
    (loadCount : m.load32 1623708 = some count) (nonempty : count ≠ 0#32)
    (loadPtr : m.load32 1623712 = some ptr)
    (release : Coreutils.f816 host fuel m w 1048544#32 g1 ptr =
      .ok [] ⟨md, [.i32 1048544#32, .i32 g1], w⟩) :
    Coreutils.f127.n16 host fuel m w 1048544#32 g1 l0 1048544#32 l2 l3 l4 l5 l6 l7 =
      Coreutils.f127.n18 host fuel md w 1048544#32 g1 l0 1048544#32 l2 l3 l4 l5 l6 l7 := by
  have nz : (count == 0#32) = false := beq_eq_false_iff_ne.mpr nonempty
  rw [Coreutils.f127.n16.eq]
  simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.zero_add, loadCount, nz,
    optK, I32.ofBool, I32.isZero_eq, sealv_eq, BitVec.reduceBEq, Bool.cond_true,
    Bool.cond_false, loadPtr, release, callRetK, decodeTuple, decodeVal]

/-- Checked first-shutdown dispatch from the observed runtime state shape.
    The compiler runs f53 before freeing the buffer. This theorem exposes
    both that exact call and the tag it must return for the observed route. -/
theorem shutdown_prefix {σ : Type} (host : Host σ) (fuel : Nat)
    (m m1 m3 m4 m5 m6 m7 m8 m53 : Mem) (w : World σ) (g1 : BitVec 32)
    (flag : m.load8 1623768 = some 0#8)
    (mark : m.store8 1623768 2#8 = some m1)
    (arg : m1.load8 1048575 = some 1#8)
    (clearArg : m1.store8 1048575 0#8 = some m3)
    (scratch : m3.store8 1048551 0#8 = some m4)
    (stdoutInit : m4.load8 1623728 = some 3#8)
    (threadId : m4.load64 1623752 = some 1#64)
    (owner : m4.load64 1623688 = some 0#64)
    (unlocked : m4.load8 1623700 = some 0#8)
    (lock : m4.store8 1623700 1#8 = some m5)
    (own : m5.store64 1623688 1#64 = some m6)
    (reader : m6.store32 1623696 1#32 = some m7)
    (count : m7.load32 1623704 = some 0#32)
    (markCount : m7.store32 1623704 4294967295#32 = some m8)
    (noTag : m8.load8 1623720 = some 0#8)
    (drop : Coreutils.f53 host fuel m8 w 1048544#32 g1 1048552#32 1623708#32 =
      .ok [] ⟨m53, [.i32 1048544#32, .i32 g1], w⟩)
    (tag : m53.load8 1048552 = some 255#8) :
    Coreutils.f127 host (fuel+1) m w 1048560#32 g1 1048575#32 =
      Coreutils.f127.n16 host fuel m53 w 1048544#32 g1 1#32 1048544#32 0#32
        1#64 0#64 0#64 0#32 0#32 := by
  rw [Coreutils.f127.eq_succ, Coreutils.f127.n0.eq]
  simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.zero_add, Nat.add_zero,
    Nat.reduceAdd, BitVec.reduceAdd, BitVec.reduceSub, flag, mark, arg, clearArg, scratch,
    stdoutInit, threadId, owner, unlocked, lock, own, reader, count, markCount, noTag, drop, tag,
    (show I32.isIdx 0#32 0 = true from by rw [I32.isIdx_eq]; decide),
    (show (1#32 != 1#32) = false from by decide),
    (show (1#64 != 0#64) = true from by decide),
    (show (255#32 != 3#32) = true from by decide),
    (show BitVec.setWidth 32 0#8 = 0#32 from rfl),
    (show BitVec.setWidth 32 1#8 = 1#32 from rfl),
    (show BitVec.setWidth 32 3#8 = 3#32 from rfl),
    (show BitVec.setWidth 32 255#8 = 255#32 from rfl),
    (show BitVec.setWidth 8 0#32 = 0#8 from rfl),
    (show BitVec.setWidth 8 1#32 = 1#8 from rfl),
    (show BitVec.setWidth 8 2#32 = 2#8 from rfl),
    optK, callRetK, decodeTuple, decodeVal, I32.ofBool, I32.isZero_eq, sealv_eq,
    BitVec.reduceBEq, Bool.cond_true, Bool.cond_false, Bool.not_false, Bool.not_true,
    Coreutils.f127.n1.eq, Coreutils.f127.n6.eq, Coreutils.f127.n8.eq, Coreutils.f127.n11.eq]

#print axioms shutdown_prefix
#print axioms finish_shutdown
#print axioms real_release_call
/-- End-to-end f127 behavior on the observed branch, leaving its two named
    helper calls and their local memory contracts explicitly visible. -/
theorem shutdown_via_empty_flush_and_release {σ : Type} (host : Host σ) (fuel : Nat)
    (m m1 m3 m4 m5 m6 m7 m8 m53 md d1 d3 d5 d6 d7 d8 d9 final : Mem)
    (w : World σ) (g1 readCount ptr : BitVec 32)
    (flag : m.load8 1623768 = some 0#8)
    (mark : m.store8 1623768 2#8 = some m1)
    (arg : m1.load8 1048575 = some 1#8)
    (clearArg : m1.store8 1048575 0#8 = some m3)
    (scratch : m3.store8 1048551 0#8 = some m4)
    (stdoutInit : m4.load8 1623728 = some 3#8)
    (threadId : m4.load64 1623752 = some 1#64)
    (owner : m4.load64 1623688 = some 0#64)
    (unlocked : m4.load8 1623700 = some 0#8)
    (lock : m4.store8 1623700 1#8 = some m5)
    (own : m5.store64 1623688 1#64 = some m6)
    (reader : m6.store32 1623696 1#32 = some m7)
    (count : m7.load32 1623704 = some 0#32)
    (markCount : m7.store32 1623704 4294967295#32 = some m8)
    (noTag : m8.load8 1623720 = some 0#8)
    (drop : Coreutils.f53 host fuel m8 w 1048544#32 g1 1048552#32 1623708#32 =
      .ok [] ⟨m53, [.i32 1048544#32, .i32 g1], w⟩)
    (tag : m53.load8 1048552 = some 255#8)
    (countOfFree : m53.load32 1623708 = some readCount)
    (nonempty : readCount ≠ 0#32)
    (freePtr : m53.load32 1623712 = some ptr)
    (free : Coreutils.f816 host fuel m53 w 1048544#32 g1 ptr =
      .ok [] ⟨md, [.i32 1048544#32, .i32 g1], w⟩)
    (clearBuf : md.store64 1623708 4294967296#64 = some d1)
    (loadCounter : d1.load32 1623704 = some 4294967295#32)
    (setCounter : d1.store32 1623704 0#32 = some d3)
    (loadReaders : d3.load32 1623696 = some 1#32)
    (clearReaders : d3.store32 1623696 0#32 = some d5)
    (dropFlag : d5.store8 1623720 0#8 = some d6)
    (dropSpare : d6.store32 1623716 0#32 = some d7)
    (clearOwner : d7.store64 1623688 0#64 = some d8)
    (unlock : d8.store8 1623700 0#8 = some d9)
    (done : d9.store8 1623768 3#8 = some final) :
    Coreutils.f127 host (fuel+1) m w 1048560#32 g1 1048575#32 =
      .ok [] ⟨final, [.i32 1048560#32, .i32 g1], w⟩ := by
  rw [shutdown_prefix host fuel m m1 m3 m4 m5 m6 m7 m8 m53 w g1 flag mark arg
    clearArg scratch stdoutInit threadId owner unlocked lock own reader count markCount noTag drop tag]
  rw [real_release_call host fuel m53 md w g1 readCount ptr 1#32 0#32 0#32 0#32
    1#64 0#64 0#64 countOfFree nonempty freePtr free]
  exact finish_shutdown host fuel md d1 d3 d5 d6 d7 d8 d9 final w g1 1#32 0#32 0#32 0#32
    1#64 0#64 0#64 clearBuf loadCounter setCounter loadReaders clearReaders dropFlag dropSpare clearOwner unlock done

#print axioms shutdown_via_empty_flush_and_release
end CatRuntimeShutdown
