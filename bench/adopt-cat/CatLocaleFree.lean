/- The two frees in setup_localization at f105 offsets 0x149e3 and
   0x14a85. The first inserts the language buffer into an empty small
   bin. The second merges its copy into the allocator's top chunk.
   All stores and branches are derived from the lifted allocator. -/
import Coreutils
import Showcase.AbstractCalls
import CatHeapTrace

open Wasm2Lean Coreutils CatHeapTrace
namespace CatLocaleFree
set_option maxHeartbeats 150000
set_option maxRecDepth 30000
set_option Elab.async false

/-- Three metadata words before freeing the original five-byte buffer. -/
structure First (m : Mem) : Prop where
  chunk : m.load32 1624700 = some 19#32
  next : m.load32 1624716 = some 19#32
  bins : m.load32 1624160 = some 0#32

/-- Metadata before freeing its copy, after language parsing. -/
structure Second (m : Mem) : Prop where
  chunk : m.load32 1624924 = some 19#32
  next : m.load32 1624940 = some 13409#32
  top : m.load32 1624184 = some 1624936#32
  topSize : m.load32 1624172 = some 13408#32
  victim : m.load32 1624180 = some 0#32

def t816_1624704 : Trace :=
  (.seq (.seq (.seq (.read 1624700 19)
    (.read 1624716 19))
    (.seq (.write 1624716 18)
    (.seq (.write 1624712 16)
    (.write 1624700 17))))
    (.seq (.seq (.read 1624160 0)
    (.seq (.write 1624160 4)
    (.write 1624228 1624696)))
    (.seq (.write 1624224 1624696)
    (.seq (.write 1624708 1624216)
    (.write 1624704 1624216)))))

def t816_1624928 : Trace :=
  (.seq (.seq (.seq (.read 1624924 19)
    (.read 1624940 13409))
    (.seq (.read 1624184 1624936)
    (.write 1624184 1624920)))
    (.seq (.seq (.read 1624172 13408)
    (.write 1624172 13424))
    (.seq (.write 1624924 13425)
    (.read 1624180 0))))

def first (m : Mem) : Mem := t816_1624704.effect m
def second (m : Mem) : Mem := t816_1624928.effect m

attribute [local irreducible] Mem.write32 Mem.load32 Mem.store32

private theorem extendFrame {lo hi a : Nat} {v : BitVec 32} {m n : Mem}
    (h : Mem.EqOutside lo hi m n) (ha : lo ≤ a) (hb : a + 4 ≤ hi) :
    Mem.EqOutside lo hi m (n.write32 a v) :=
  h.trans (Mem.EqOutside.write32 n v ha hb)

theorem first_frame (m : Mem) : Mem.EqOutside 1624160 1624720 m (first m) := by
  dsimp only [first, t816_1624704, Trace.effect]
  repeat' first | exact Mem.EqOn.refl _ _ | refine extendFrame ?_ (by decide) (by decide)

theorem second_frame (m : Mem) : Mem.EqOutside 1624172 1624928 m (second m) := by
  dsimp only [second, t816_1624928, Trace.effect]
  repeat' first | exact Mem.EqOn.refl _ _ | refine extendFrame ?_ (by decide) (by decide)

theorem first_size (m : Mem) : (first m).size = m.size := (first_frame m).size
theorem second_size (m : Mem) : (second m).size = m.size := (second_frame m).size

private theorem firstValid (m : Mem) (h : First m) : t816_1624704.Valid m := by
  have fit := (Mem.load32_eq_some_iff.mp h.next).1
  have bins := (Mem.load32_eq_some_iff.mp h.bins).2
  dsimp only [t816_1624704, Trace.Valid, Trace.effect]
  refine ⟨⟨⟨h.chunk, h.next⟩, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  all_goals first
    | exact Mem.store32_eq_some (by (try simp only [Mem.size_write32]); omega)
    | rw [Mem.load32_eq_some (by (try simp only [Mem.size_write32]); omega)]
      simp (disch := decide) only [Mem.read32_write32_disjoint, bins]

private theorem secondValid (m : Mem) (h : Second m) : t816_1624928.Valid m := by
  have fit := (Mem.load32_eq_some_iff.mp h.next).1
  have size := (Mem.load32_eq_some_iff.mp h.topSize).2
  have victim := (Mem.load32_eq_some_iff.mp h.victim).2
  dsimp only [t816_1624928, Trace.Valid, Trace.effect]
  refine ⟨⟨⟨h.chunk, h.next⟩, h.top, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  all_goals first
    | exact Mem.store32_eq_some (by (try simp only [Mem.size_write32]); omega)
    | rw [Mem.load32_eq_some (by (try simp only [Mem.size_write32]); omega)]
      simp (disch := decide) only [Mem.read32_write32_disjoint, size, victim]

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
  `(tactic| simp only [callRetK, decodeTuple, decodeVal, optK, I32.isZero_eq, I32.ofBool,
    Bool.cond_true, Bool.cond_false, Nat.reduceAdd, Nat.add_zero, Nat.zero_add,
    I32.shl, I32.shrU, I32.rotl, I32.clz, BitVec.reduceClz, BitVec.reduceHShiftLeft,
    BitVec.reduceHShiftLeft', BitVec.reduceHShiftRight, BitVec.reduceHShiftRight',
    BitVec.reduceShiftLeft, BitVec.reduceToNat, BitVec.reduceAdd,
    BitVec.reduceSub, BitVec.reduceMul, BitVec.reduceBEq, BitVec.reduceBNe, BitVec.reduceAnd,
    BitVec.reduceOr, BitVec.reduceXOr, BitVec.reduceULE, BitVec.reduceULT, *, $hs,*])

variable {σ : Type} (host : Host σ) (fuel : Nat) (m : Mem) (w : World σ) (sp g : BitVec 32)

private theorem read64_second (m : Mem) (a : Nat) (h : a + 8 ≤ 1624172) :
    (second m).read64 a = m.read64 a :=
  (second_frame m).read64 a (fun i hi => Or.inl (by omega))

/-- f105 copies the three parsed words to its stack before the second
    release. They survive the free and the subsequent downward copy. -/
theorem parsedLanguage (m : Mem) (fit : 1638400 ≤ m.size) :
    let m33 := m.write64 1047900 91624537325568#64
    let m34 := m33.write64 1047892 91624537325823#64
    let m35 := m34.write64 1047884 28261#64
    let m36 := m35.write32 1047880 4294967295#32
    let m37 := second m36
    let m38 := m37.write64 1047872 91624537325568#64
    let m39 := m38.write64 1047864 91624537325823#64
    m37.load64 1047900 = some 91624537325568#64 ∧
    m38.load64 1047892 = some 91624537325823#64 ∧
    m39.load64 1047884 = some 28261#64 := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  all_goals
    rw [Mem.load64_eq_some (by simp only [Mem.size_write32, Mem.size_write64, second_size]; omega)]
    simp (disch := decide) only [Mem.read64_write64_disjoint, read64_second, Mem.read64_write32_disjoint]
    rw [Mem.read64_write64_same (by (try simp only [Mem.size_write64]); omega)]

private theorem part1624704_0 (h : t816_1624704.Valid m) :
    f817.n0 host (fuel+1+1+1+1) m w sp g
      1624704#32 0#32 0#32 0#32 0#32 0#32 0#32 0#32 0#32 =
    .ok [] ⟨(t816_1624704.effect m), [.i32 sp, .i32 g], w⟩ := by
  dsimp only [t816_1624704, Trace.Valid, Trace.effect] at h ⊢
  abstract_calls [@f817.n0.eq, @f817.n2.eq, @f817.n6.eq, @f817.n10.eq, @f817.n18.eq, h]
  as_aux_lemma => heap_step [h]

theorem free1624704 (h : t816_1624704.Valid m) :
    f816 host (fuel+1+1+1+1+1+1) m w sp g 1624704#32 =
      .ok [] ⟨t816_1624704.effect m, [.i32 sp, .i32 g], w⟩ := by
  rw [f816.eq_succ, f816.n0.eq, f817.eq_succ]
  rw [part1624704_0 host fuel _ w sp g h]
  simp only [callRetK, decodeTuple, decodeVal]

private theorem part1624928_0 (h : t816_1624928.Valid m) :
    f817.n0 host (fuel+1+1+1+1) m w sp g
      1624928#32 0#32 0#32 0#32 0#32 0#32 0#32 0#32 0#32 =
    .ok [] ⟨(t816_1624928.effect m), [.i32 sp, .i32 g], w⟩ := by
  dsimp only [t816_1624928, Trace.Valid, Trace.effect] at h ⊢
  abstract_calls [@f817.n0.eq, @f817.n2.eq, @f817.n1.eq, h]
  as_aux_lemma => heap_step [h]

theorem free1624928 (h : t816_1624928.Valid m) :
    f816 host (fuel+1+1+1+1+1+1) m w sp g 1624928#32 =
      .ok [] ⟨t816_1624928.effect m, [.i32 sp, .i32 g], w⟩ := by
  rw [f816.eq_succ, f816.n0.eq, f817.eq_succ]
  rw [part1624928_0 host fuel _ w sp g h]
  simp only [callRetK, decodeTuple, decodeVal]

theorem callFirst (h : First m) :
    f816 host (fuel+11) m w 1047792#32 0#32 1624704#32 =
      .ok [] ⟨first m, [.i32 1047792#32, .i32 0#32], w⟩ :=
  free1624704 host (fuel+5) m w 1047792#32 0#32 (firstValid m h)

theorem callSecond (h : Second m) :
    f816 host (fuel+11) m w 1047792#32 0#32 1624928#32 =
      .ok [] ⟨second m, [.i32 1047792#32, .i32 0#32], w⟩ :=
  free1624928 host (fuel+5) m w 1047792#32 0#32 (secondValid m h)

#print axioms parsedLanguage
#print axioms callFirst
#print axioms callSecond
end CatLocaleFree
