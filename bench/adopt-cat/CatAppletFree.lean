/- Three frees on the default applet path. The finite traces record the
   complete loads and stores of f817 at byte offsets 0xaf5, 0x1441, 0x1466
   in the caller f17. Each step is checked against lifted guest equations. -/
import Coreutils
import Showcase.AbstractCalls
import CatHeapTrace

open Wasm2Lean Coreutils CatHeapTrace
namespace CatAppletFree
set_option maxHeartbeats 150000
set_option maxRecDepth 30000
set_option Elab.async false

/-- The old argument vector just after its contents are copied. -/
structure Copied (m : Mem) : Prop where
  chunk : m.load32 1658988 = some 19#32
  next : m.load32 1659004 = some 51#32
  bins : m.load32 1624160 = some 16#32

/-- Argument name and vector after parsing. The first free changes the
    list head. The second free reads that updated head. -/
structure Parsed (m : Mem) : Prop where
  fit : 1670696 ≤ m.size
  name : m.load32 1624684 = some 19#32
  nextName : m.load32 1624700 = some 19#32
  bins : m.load32 1624160 = some 4#32
  headPtr : m.load32 1624224 = some 1670680#32
  vector : m.load32 1669900 = some 19#32
  nextVector : m.load32 1669916 = some 19#32

def t816_1658992 : Trace :=
  (.seq (.seq (.seq (.read 1658988 19)
    (.read 1659004 51))
    (.seq (.write 1659004 50)
    (.seq (.write 1659000 16)
    (.write 1658988 17))))
    (.seq (.seq (.read 1624160 16)
    (.seq (.write 1624160 20)
    (.write 1624228 1658984)))
    (.seq (.write 1624224 1658984)
    (.seq (.write 1658996 1624216)
    (.write 1658992 1624216)))))

def t816_1624688 : Trace :=
  (.seq (.seq (.seq (.read 1624684 19)
    (.read 1624700 19))
    (.seq (.write 1624700 18)
    (.seq (.write 1624696 16)
    (.write 1624684 17))))
    (.seq (.seq (.read 1624160 4)
    (.seq (.read 1624224 1670680)
    (.write 1670692 1624680)))
    (.seq (.write 1624224 1624680)
    (.seq (.write 1624692 1624216)
    (.write 1624688 1670680)))))

def t816_1669904 : Trace :=
  (.seq (.seq (.seq (.read 1669900 19)
    (.read 1669916 19))
    (.seq (.write 1669916 18)
    (.seq (.write 1669912 16)
    (.write 1669900 17))))
    (.seq (.seq (.read 1624160 4)
    (.seq (.read 1624224 1624680)
    (.write 1624692 1669896)))
    (.seq (.write 1624224 1669896)
    (.seq (.write 1669908 1624216)
    (.write 1669904 1624680)))))

def released (m : Mem) : Mem := t816_1658992.effect m
def releasedName (m : Mem) : Mem := t816_1624688.effect m
def releasedArgs (m : Mem) : Mem := t816_1669904.effect (releasedName m)

attribute [local irreducible] Mem.write32 Mem.load32 Mem.store32

private theorem copiedValid (m : Mem) (h : Copied m) : t816_1658992.Valid m := by
  have fit := (Mem.load32_eq_some_iff.mp h.next).1
  have bins := (Mem.load32_eq_some_iff.mp h.bins).2
  dsimp only [t816_1658992, Trace.Valid, Trace.effect]
  refine ⟨⟨⟨h.chunk, h.next⟩, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  all_goals first
    | exact Mem.store32_eq_some (by (try simp only [Mem.size_write32]); omega)
    | rw [Mem.load32_eq_some (by (try simp only [Mem.size_write32]); omega)]
      simp (disch := decide) only [Mem.read32_write32_disjoint, bins]

private theorem parsedValid (m : Mem) (h : Parsed m) :
    t816_1624688.Valid m ∧ t816_1669904.Valid (releasedName m) := by
  have fit := h.fit
  have bins := (Mem.load32_eq_some_iff.mp h.bins).2
  have headPtr := (Mem.load32_eq_some_iff.mp h.headPtr).2
  have vec := (Mem.load32_eq_some_iff.mp h.vector).2
  have nextVec := (Mem.load32_eq_some_iff.mp h.nextVector).2
  dsimp only [releasedName, t816_1624688, t816_1669904, Trace.Valid, Trace.effect]
  refine ⟨⟨⟨⟨h.name, h.nextName⟩, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩,
    ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  all_goals first
    | exact Mem.store32_eq_some (by (try simp only [Mem.size_write32]); omega)
    | rw [Mem.load32_eq_some (by (try simp only [Mem.size_write32]); omega)]
      simp (disch := decide) only [Mem.read32_write32_disjoint, bins, headPtr, vec, nextVec]
  rw [Mem.read32_write32_same (by (try simp only [Mem.size_write32]); omega)]

theorem count (m : Mem) (h : m.load32 982496 = some 1#32) :
    (releasedName m).load32 982496 = some 1#32 := by
  have fit := (Mem.load32_eq_some_iff.mp h).1
  dsimp only [releasedName, t816_1624688, Trace.effect]
  rw [Mem.load32_eq_some (by (try simp only [Mem.size_write32]); omega)]
  simp (disch := decide) only [Mem.read32_write32_disjoint, (Mem.load32_eq_some_iff.mp h).2]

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

private theorem part1658992_0 (h : t816_1658992.Valid m) :
    f817.n0 host (fuel+1+1+1+1) m w sp g
      1658992#32 0#32 0#32 0#32 0#32 0#32 0#32 0#32 0#32 =
    .ok [] ⟨(t816_1658992.effect m), [.i32 sp, .i32 g], w⟩ := by
  dsimp only [t816_1658992, Trace.Valid, Trace.effect] at h ⊢
  abstract_calls [@f817.n0.eq, @f817.n2.eq, @f817.n6.eq, @f817.n10.eq, @f817.n18.eq, h]
  as_aux_lemma => heap_step [h]

theorem free1658992 (h : t816_1658992.Valid m) :
    f816 host (fuel+1+1+1+1+1+1) m w sp g 1658992#32 =
      .ok [] ⟨t816_1658992.effect m, [.i32 sp, .i32 g], w⟩ := by
  rw [f816.eq_succ, f816.n0.eq, f817.eq_succ]
  rw [part1658992_0 host fuel _ w sp g h]
  simp only [callRetK, decodeTuple, decodeVal]

private theorem part1624688_0 (h : t816_1624688.Valid m) :
    f817.n0 host (fuel+1+1+1+1) m w sp g
      1624688#32 0#32 0#32 0#32 0#32 0#32 0#32 0#32 0#32 =
    .ok [] ⟨(t816_1624688.effect m), [.i32 sp, .i32 g], w⟩ := by
  dsimp only [t816_1624688, Trace.Valid, Trace.effect] at h ⊢
  abstract_calls [@f817.n0.eq, @f817.n2.eq, @f817.n6.eq, @f817.n10.eq, @f817.n17.eq, @f817.n18.eq, h]
  as_aux_lemma => heap_step [h]

theorem free1624688 (h : t816_1624688.Valid m) :
    f816 host (fuel+1+1+1+1+1+1) m w sp g 1624688#32 =
      .ok [] ⟨t816_1624688.effect m, [.i32 sp, .i32 g], w⟩ := by
  rw [f816.eq_succ, f816.n0.eq, f817.eq_succ]
  rw [part1624688_0 host fuel _ w sp g h]
  simp only [callRetK, decodeTuple, decodeVal]

private theorem part1669904_0 (h : t816_1669904.Valid m) :
    f817.n0 host (fuel+1+1+1+1) m w sp g
      1669904#32 0#32 0#32 0#32 0#32 0#32 0#32 0#32 0#32 =
    .ok [] ⟨(t816_1669904.effect m), [.i32 sp, .i32 g], w⟩ := by
  dsimp only [t816_1669904, Trace.Valid, Trace.effect] at h ⊢
  abstract_calls [@f817.n0.eq, @f817.n2.eq, @f817.n6.eq, @f817.n10.eq, @f817.n17.eq, @f817.n18.eq, h]
  as_aux_lemma => heap_step [h]

theorem free1669904 (h : t816_1669904.Valid m) :
    f816 host (fuel+1+1+1+1+1+1) m w sp g 1669904#32 =
      .ok [] ⟨t816_1669904.effect m, [.i32 sp, .i32 g], w⟩ := by
  rw [f816.eq_succ, f816.n0.eq, f817.eq_succ]
  rw [part1669904_0 host fuel _ w sp g h]
  simp only [callRetK, decodeTuple, decodeVal]

theorem callReleased (h : Copied m) :
    f816 host (fuel+11) m w sp g 1658992#32 =
      .ok [] ⟨released m, [.i32 sp, .i32 g], w⟩ :=
  free1658992 host (fuel+5) m w sp g (copiedValid m h)

theorem callReleasedName (h : Parsed m) :
    f816 host (fuel+11) m w sp g 1624688#32 =
      .ok [] ⟨releasedName m, [.i32 sp, .i32 g], w⟩ :=
  free1624688 host (fuel+5) m w sp g (parsedValid m h).1

theorem callReleasedArgs (h : Parsed m) :
    f816 host (fuel+11) (releasedName m) w sp g 1669904#32 =
      .ok [] ⟨releasedArgs m, [.i32 sp, .i32 g], w⟩ :=
  free1669904 host (fuel+5) (releasedName m) w sp g (parsedValid m h).2

#print axioms callReleased
#print axioms callReleasedName
#print axioms callReleasedArgs
end CatAppletFree
