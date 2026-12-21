/- Free the 124-byte formatted error string stored by localization.
   The trace for its 128-byte chunk inserts it into an empty small bin. -/
import CatErrorLift
import CatHeapTrace
import Showcase.AbstractCalls

open Wasm2Lean Coreutils CatHeapTrace CatErrorLift
namespace CatLocaleDrop
set_option maxHeartbeats 400000
set_option maxRecDepth 30000
set_option Elab.async false

structure Layout (m : Mem) : Prop where
  tag : m.load32 1047808 = some 7#32
  cap : m.load32 1047812 = some 124#32
  ptr : m.load32 1047816 = some 1624800#32
  chunk : m.load32 1624796 = some 131#32
  next : m.load32 1624924 = some 35#32
  bins : m.load32 1624160 = some 16#32

def release : Trace :=
  (.seq (.seq (.seq (.read 1624796 131)
    (.read 1624924 35))
    (.seq (.write 1624924 34)
    (.seq (.write 1624920 128)
    (.write 1624796 129))))
    (.seq (.seq (.read 1624160 16)
    (.seq (.write 1624160 65552)
    (.write 1624340 1624792)))
    (.seq (.write 1624336 1624792)
    (.seq (.write 1624804 1624328)
    (.write 1624800 1624328)))))

def result (m : Mem) := release.effect m

theorem sentinel (m : Mem) (h : m.load32 1048432 = some 4294967295#32) :
    (result m).load32 1048432 = some 4294967295#32 := by
  simp (disch := decide) only [result, release, Trace.effect, Mem.load32_eq_some_iff,
    Mem.size_write32, Mem.read32_write32_disjoint]
  exact Mem.load32_eq_some_iff.mp h

attribute [local irreducible] Mem.write32 Mem.load32 Mem.store32

private theorem valid (m : Mem) (h : Layout m) : release.Valid m := by
  have fit := (Mem.load32_eq_some_iff.mp h.next).1
  have bins := (Mem.load32_eq_some_iff.mp h.bins).2
  dsimp only [release, Trace.Valid, Trace.effect]
  refine ⟨⟨⟨h.chunk, h.next⟩, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  all_goals first
    | exact Mem.store32_eq_some (by (try simp only [Mem.size_write32]); omega)
    | rw [Mem.load32_eq_some (by (try simp only [Mem.size_write32]); omega)]
      simp (disch := decide) only [Mem.read32_write32_disjoint, bins]

attribute [local irreducible] Coreutils.module f816 f817
  Mem.write64 Mem.store64

@[local congr] theorem lazyCond {α : Type} (b b' : Bool) (h : b = b') (x y : α) :
    (bif b then x else y) = (bif b' then x else y) := by rw [h]

@[local congr] theorem lazyOpt {α β : Type} (x x' : Option β) (h : x = x') (f : β → α) (e : α) :
    optK x f e = optK x' f e := by rw [h]

@[local congr] theorem lazyCall {σ α : Type} (rs gs : List ValType) (r r' : FRes σ) (h : r = r')
    (ok : Tuple rs → Mem → Tuple gs → World σ → α) (trap : Store σ → α)
    (exit : BitVec 32 → Store σ → α) (oof invalid unsupported : α) :
    callRetK rs gs r ok trap exit oof invalid unsupported =
      callRetK rs gs r' ok trap exit oof invalid unsupported := by rw [h]

local macro "heap_step " "[" hs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp only [callRetK, decodeTuple, decodeVal, optK, I32.isZero_eq, I32.ofBool, I32.isIdx_eq, Nat.reduceBEq,
    Bool.cond_true, Bool.cond_false, Nat.reduceAdd, Nat.add_zero, Nat.zero_add,
    I32.shl, I32.shrU, I32.rotl, I32.clz, BitVec.reduceClz, BitVec.reduceHShiftLeft,
    BitVec.reduceHShiftLeft', BitVec.reduceHShiftRight, BitVec.reduceHShiftRight',
    BitVec.reduceShiftLeft, BitVec.reduceToNat, BitVec.reduceAdd,
    BitVec.reduceSub, BitVec.reduceMul, BitVec.reduceBEq, BitVec.reduceBNe, BitVec.reduceAnd,
    BitVec.reduceOr, BitVec.reduceXOr, BitVec.reduceULE, BitVec.reduceULT, *, $hs,*])

variable {σ : Type} (host : Host σ) (fuel : Nat) (m : Mem) (w : World σ) (sp g : BitVec 32)

private theorem part1624800_0 (h : release.Valid m) :
    f817.n0 host (fuel+1+1+1+1) m w sp g
      1624800#32 0#32 0#32 0#32 0#32 0#32 0#32 0#32 0#32 =
    .ok [] ⟨(release.effect m), [.i32 sp, .i32 g], w⟩ := by
  dsimp only [release, Trace.Valid, Trace.effect] at h ⊢
  abstract_calls [@f817.n0.eq, @f817.n2.eq, @f817.n6.eq, @f817.n10.eq, @f817.n18.eq, h]
  as_aux_lemma => heap_step [h]

theorem free1624800 (h : release.Valid m) :
    f816 host (fuel+1+1+1+1+1+1) m w sp g 1624800#32 =
      .ok [] ⟨release.effect m, [.i32 sp, .i32 g], w⟩ := by
  rw [f816.eq_succ, f816.n0.eq, f817.eq_succ]
  rw [part1624800_0 host fuel _ w sp g h]
  simp only [callRetK, decodeTuple, decodeVal]


theorem drop (h : Layout m) :
    f637 host (fuel+11) m w 1047792#32 0#32 1047808#32 =
      .ok [] ⟨result m, [.i32 1047792#32, .i32 0#32], w⟩ := by
  have body := free1624800 host (fuel+4) m w 1047792#32 0#32 (valid m h)
  unfold result
  abstract_calls [@dropError.eq_succ, @dropError.n0.eq, @dropError.n6.eq,
    @dropError.n9.eq, @dropError.n19.eq, @dropError.n10.eq, h.tag, h.cap, h.ptr, body]
  as_aux_lemma => heap_step [body]

#print axioms drop
end CatLocaleDrop
