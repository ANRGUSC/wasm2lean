import Guard
import Call

/-! A theorem for the guard and the checker together. The argument `core`
    stands for the checker core. No behavior of the checker is assumed.
    In particular, this does not discharge the unguarded refinement. -/

namespace IntervalGuard
open Wasm2Lean
variable {σ : Type}

def initial (st : Store σ) : Store (Instance σ) :=
  ⟨st.mem, [], ⟨(st.globals, st.world), []⟩⟩

noncomputable def guarded (core : Module) (host : Host σ) (fuel : Nat)
    (st : Store σ) (a : Args) : FRes (Instance σ) :=
  Guard.f1 (link core host fuel) 1 st.mem (initial st).world a.mp a.ms a.rp a.rs a.pp a.ps

/-- Reduce the execution of the exact guard bytes to its comparison and
    an invocation of the checker with the original six arguments. -/
theorem behavior (core : Module) (host : Host σ) (fuel : Nat) (st : Store σ)
    (a : Args) (q : Bounds) (h : Encodes st.mem a.mp a.ms q.bytes) :
    succeeds (guarded core host fuel st a) ↔
      (BitVec.setWidth 32 (ascii q.hi).toBitVec).ult
        (BitVec.setWidth 32 (ascii q.lo).toBitVec) = true ∧
      succeeds (invoke host fuel core 1920 a.values st) := by
  unfold guarded
  rw [Guard.f1.eq_succ, Guard.f1.n0.eq, second_address h, h.reads _ _ q.first,
      h.reads _ _ q.second]
  exact afterCall_iff _ a (initial st) (invoke host fuel core 1920 a.values st)

/-- On canonical inputs the guard is exact for strict separation by the first
    digit. In particular it passes every successful checker call for
    single-digit bounds satisfying the interval contradiction. -/
theorem acceptance_iff (core : Module) (host : Host σ) (fuel : Nat) (st : Store σ)
    (a : Args) (q : Bounds) (h : Encodes st.mem a.mp a.ms q.bytes) :
    succeeds (guarded core host fuel st a) ↔
      q.hi.val < q.lo.val ∧ succeeds (invoke host fuel core 1920 a.values st) := by
  rw [behavior core host fuel st a q h]
  refine and_congr ⟨digit_lt, ?_⟩ Iff.rfl
  intro hlt
  rw [BitVec.ult_iff_toNat_lt, BitVec.toNat_setWidth, BitVec.toNat_setWidth]
  change (48 + q.hi.val) % 256 % 2 ^ 32 < (48 + q.lo.val) % 256 % 2 ^ 32
  omega

/-- Every successful guarded call entails a successful unmodified checker
    call on the same three buffers and a contradiction in the encoded rows.
    The proof also applies if the checker would have accepted a bad proof. -/
theorem sound (core : Module) (host : Host σ) (fuel : Nat) (st : Store σ)
    (a : Args) (q : Bounds) (receipt pins : ByteArray)
    (h : BoundInput st.mem a q receipt pins)
    (run : succeeds (guarded core host fuel st a)) :
    succeeds (invoke host fuel core 1920 a.values st) ∧ q.upper < q.lower := by
  obtain ⟨lt, coreOK⟩ := (behavior core host fuel st a q h.manifest).mp run
  exact ⟨coreOK, q.separated (digit_lt lt)⟩

theorem infeasible (core : Module) (host : Host σ) (fuel : Nat) (st : Store σ)
    (a : Args) (q : Bounds) (receipt pins : ByteArray)
    (h : BoundInput st.mem a q receipt pins)
    (run : succeeds (guarded core host fuel st a)) :
    ¬ ∃ x : Int, x ≤ q.upper ∧ -x ≤ -q.lower := by
  have hlt := (sound core host fuel st a q receipt pins h run).2
  rintro ⟨x, _, _⟩
  omega

#print axioms Guard.decode_eq
#print axioms behavior
#print axioms acceptance_iff
#print axioms sound
#print axioms infeasible

end IntervalGuard
