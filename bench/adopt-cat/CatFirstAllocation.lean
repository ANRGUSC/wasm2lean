/- Exact cold-start allocator prefix for the canonical first four-byte request. -/
import Coreutils
import Wasm2Lean.MemLemmas
import Std.Tactic.BVDecide

open Wasm2Lean
namespace CatFirstAllocation
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

def cookie : BitVec 32 := ((1048344#32 &&& 4294967280#32) ^^^ 1431655768#32)

def prepare (m : Mem) : Mem :=
  let a1 := m.write32 1624640 65536#32
  let a2 := a1.write64 1624644 18446744073709551615#64
  let a3 := a2.write32 1624636 65536#32
  let a4 := a3.write32 1624632 cookie
  let a5 := a4.write32 1624652 0#32
  let a6 := a5.write32 1624604 0#32
  let a7 := a6.write32 1624608 1624656#32
  let a8 := a7.write32 1624176 1624656#32
  let a9 := a8.write32 1624196 cookie
  let a10 := a9.write32 1624192 4294967295#32
  let a11 := a10.write32 1624612 13744#32
  let a12 := a11.write32 1624596 13744#32
  a12.write32 1624592 13744#32

theorem cold_prefix {σ : Type} (host : Host σ) (fuel : Nat) (m : Mem) (w : World σ)
    (g1 : BitVec 32) (a : m.load32 1624184 = some 0#32)
    (b : m.load32 1624632 = some 0#32) (fit : 1624656 ≤ m.size) :
    Coreutils.f814 host (fuel+1) m w 1048352#32 g1 4#32 =
    Coreutils.f814.n8 host fuel fuel (prepare m) w 1048336#32 g1
      4#32 1048336#32 0#32 4294967040#32 0#32 0#32 0#32 0#32 0#32 0#32 0#32 0#32 := by
  have s32 (m' : Mem) (p : Nat) (v : BitVec 32) (eq : m'.size = m.size) (h : p+4 ≤ 1624656) :
      m'.store32 p v = some (m'.write32 p v) :=
    Mem.store32_eq_some (by rw [eq]; omega)
  have s64 (m' : Mem) (p : Nat) (v : BitVec 64) (eq : m'.size = m.size) (h : p+8 ≤ 1624656) :
      m'.store64 p v = some (m'.write64 p v) :=
    Mem.store64_eq_some (by rw [eq]; omega)
  rw [Coreutils.f814.eq_succ, Coreutils.f814.n0.eq]
  simp (disch := first | rfl | decide | simp only [Mem.size_write32, Mem.size_write64]) only
    [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.zero_add, Nat.add_zero, Nat.reduceAdd,
    BitVec.reduceSub, BitVec.reduceAdd, a, b, I32.isZero_eq, BitVec.reduceBEq, Bool.cond_true,
    Bool.cond_false, optK, Coreutils.f814.n2.eq, I32.ofBool, s32, s64,
    show BitVec.ult 1638400#32 1624656#32 = false from by decide,
    show BitVec.ult 13744#32 89#32 = false from by decide]
  rfl

#print axioms cold_prefix
set_option linter.all false
attribute [local irreducible] Coreutils.f814.n8 Coreutils.f814.n15
/-- One exact bin-header batch, matching the eight compiled stores. -/
def binBatch (m : Mem) (base : BitVec 32) : Mem :=
  let m1 := m.write32 (base + 1624476#32).toNat (base + 1624464#32)
  let m2 := m1.write32 (base + 1624464#32).toNat (base + 1624456#32)
  let m3 := m2.write32 (base + 1624468#32).toNat (base + 1624456#32)
  let m4 := m3.write32 (base + 1624484#32).toNat (base + 1624472#32)
  let m5 := m4.write32 (base + 1624472#32).toNat (base + 1624464#32)
  let m6 := m5.write32 (base + 1624492#32).toNat (base + 1624480#32)
  let m7 := m6.write32 (base + 1624480#32).toNat (base + 1624472#32)
  m7.write32 (base + 1624488#32).toNat (base + 1624480#32)

def coldBins (m : Mem) : Mem :=
  let a1 := binBatch m 4294967040#32
  let a2 := binBatch a1 4294967072#32
  let a3 := binBatch a2 4294967104#32
  let a4 := binBatch a3 4294967136#32
  let a5 := binBatch a4 4294967168#32
  let a6 := binBatch a5 4294967200#32
  let a7 := binBatch a6 4294967232#32
  binBatch a7 4294967264#32

/-- The exact cold allocator's bin-initialization loop finishes in eight
    iterations. Its output is the actual bin data, not an abstract lock step. -/
theorem initializes_eight_bin_batches {σ : Type} (host : Host σ) (fuel extra : Nat)
    (m : Mem) (w : World σ) (g1 : BitVec 32) (fit : 1624656 ≤ m.size) :
    Coreutils.f814.n8 host fuel (extra+8) m w 1048336#32 g1 4#32 1048336#32
      0#32 4294967040#32 0#32 0#32 0#32 0#32 0#32 0#32 0#32 0#32 =
    Coreutils.f814.n15 host fuel (coldBins m) w 1048336#32 g1 4#32 1048336#32
      0#32 0#32 1624448#32 1624440#32 0#32 0#32 0#32 0#32 0#32 0#32 := by
  have s32 (m' : Mem) (p : Nat) (v : BitVec 32) (eq : m'.size = m.size) (h : p+4 ≤ 1624656) :
      m'.store32 p v = some (m'.write32 p v) :=
    Mem.store32_eq_some (by rw [eq]; omega)
  simp (disch := first | rfl | decide | simp only [Mem.size_write32]) only
    [Coreutils.f814.n8.eq_succ, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.add_zero,
      BitVec.reduceAdd, I32.isZero_eq, BitVec.reduceBEq, Bool.cond_true, Bool.cond_false, optK, s32]
  rfl

#print axioms initializes_eight_bin_batches

theorem cold_setup_from_four_byte_request {σ : Type} (host : Host σ) (fuel : Nat)
    (m : Mem) (w : World σ) (g1 : BitVec 32) (a : m.load32 1624184 = some 0#32)
    (b : m.load32 1624632 = some 0#32) (fit : 1624656 ≤ m.size) :
    Coreutils.f814 host (fuel+9) m w 1048352#32 g1 4#32 =
    Coreutils.f814.n15 host (fuel+8) (coldBins (prepare m)) w 1048336#32 g1 4#32 1048336#32
      0#32 0#32 1624448#32 1624440#32 0#32 0#32 0#32 0#32 0#32 0#32 := by
  have fit' : 1624656 ≤ (prepare m).size := by simpa [prepare] using fit
  change Coreutils.f814 host ((fuel+8)+1) m w 1048352#32 g1 4#32 = _
  rw [cold_prefix _ _ _ _ _ a b fit]
  exact initializes_eight_bin_batches host (fuel+8) fuel (prepare m) w g1 fit'

#print axioms cold_setup_from_four_byte_request
/-- Writes used in the first allocator split do not change disjoint words. -/
theorem load32_after_write32_away (m : Mem) (a b : Nat) (v : BitVec 32)
    (apart : a+4 ≤ b ∨ b+4 ≤ a) : (m.write32 b v).load32 a = m.load32 a := by
  by_cases fits : a+4 ≤ m.size
  · rw [Mem.load32_eq_some (by simpa only [Mem.size_write32] using fits),
        Mem.load32_eq_some fits, Mem.read32_write32_disjoint apart]
  · rw [Mem.load32_eq_none (by rw [Mem.size_write32]; omega), Mem.load32_eq_none (by omega)]

def topReady (m : Mem) : Mem :=
  let m1 := m.write32 1638348 56#32
  let m2 := m1.write32 1624188 4294967295#32
  let m3 := m2.write32 1624184 1624664#32
  let m4 := m3.write32 1624172 13680#32
  m4.write32 1624668 13681#32

theorem installs_actual_top_chunk {σ : Type} (host : Host σ) (fuel : Nat)
    (m : Mem) (w : World σ) (g1 : BitVec 32) (fit : 1638352 ≤ m.size)
    (segmentLimit : m.load32 1624648 = some 4294967295#32) :
    Coreutils.f814.n15 host fuel m w 1048336#32 g1 4#32 1048336#32
      0#32 0#32 1624448#32 1624440#32 0#32 0#32 0#32 0#32 0#32 0#32 =
    Coreutils.f814.n1 host fuel (topReady m) w 1048336#32 g1 4#32 1048336#32
      1624664#32 13680#32 1624448#32 1624440#32 0#32 0#32 0#32 0#32 0#32 0#32 := by
  have s32 (n : Mem) (a : Nat) (v : BitVec 32) (eq : n.size = m.size) (h : a+4 ≤ 1638352) :
      n.store32 a v = some (n.write32 a v) :=
    Mem.store32_eq_some (by rw [eq]; omega)
  have keep : (m.write32 1638348 56#32).load32 1624648 = some 4294967295#32 :=
    (load32_after_write32_away _ _ _ _ (Or.inl (by decide))).trans segmentLimit
  rw [Coreutils.f814.n15.eq]
  simp (disch := first | rfl | decide | simp only [Mem.size_write32]) only
    [optK, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.zero_add, Nat.add_zero, Nat.reduceAdd,
    BitVec.reduceAdd, BitVec.reduceSub, BitVec.reduceAnd, BitVec.reduceOr, s32, keep]
  rfl

#print axioms installs_actual_top_chunk
/-- Once the top chunk is formed and all other sources are empty, the exact
    small allocation uses that chunk, returning its payload pointer. -/
def splitFirst (m : Mem) : Mem :=
  let m1 := m.write32 1624684 13665#32
  let m2 := m1.write32 1624184 1624680#32
  let m3 := m2.write32 1624172 13664#32
  m3.write32 1624668 19#32

theorem top_split_returns_first {σ : Type} (host : Host σ) (fuel : Nat)
    (m : Mem) (w : World σ) (g1 : BitVec 32)
    (small : m.load32 1624160 = some 0#32)
    (tree : m.load32 1624164 = some 0#32)
    (dv : m.load32 1624168 = some 0#32)
    (topsize : m.load32 1624172 = some 13680#32)
    (fit : 1624688 ≤ m.size) :
    Coreutils.f814.n1 host fuel m w 1048336#32 g1 4#32 1048336#32
      1624664#32 13680#32 1624448#32 1624440#32 0#32 0#32 0#32 0#32 0#32 0#32 =
    .ok [.i32 1624672#32] ⟨splitFirst m, [.i32 1048352#32, .i32 g1], w⟩ := by
  have s32 (n : Mem) (a : Nat) (v : BitVec 32) (eq : n.size = m.size) (h : a+4 ≤ 1624688) :
      n.store32 a v = some (n.write32 a v) :=
    Mem.store32_eq_some (by rw [eq]; omega)
  rw [Coreutils.f814.n1.eq]
  simp (disch := first | rfl | decide | simp only [Mem.size_write32]) only
    [Coreutils.f814.n4.eq, Coreutils.f814.n11.eq, Coreutils.f814.n9.eq,
     Coreutils.f814.n16.eq, Coreutils.f814.n14.eq,
     I32.ofBool, I32.isZero_eq, BitVec.reduceBEq, Bool.cond_true, Bool.cond_false,
     BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.zero_add, Nat.add_zero, Nat.reduceAdd,
     BitVec.reduceAdd, BitVec.reduceSub, BitVec.reduceOr, BitVec.reduceAnd,
     optK, small, tree, dv, topsize, s32,
     show BitVec.ult 236#32 4#32 = false from by decide,
     show BitVec.ult 4#32 11#32 = true from by decide,
     show I32.shrU 16#32 3#32 = 2#32 from by decide,
     show I32.shrU 0#32 2#32 = 0#32 from by decide,
     show BitVec.ule 16#32 0#32 = false from by decide,
     show BitVec.ult 0#32 16#32 = true from by decide,
     show BitVec.ule 13680#32 16#32 = false from by decide]
  rfl

#print axioms top_split_returns_first
theorem initialized_bitmap_words (m : Mem) (a : Nat) (hi : a+4 ≤ 1624172) :
    (topReady (coldBins (prepare m))).load32 a = m.load32 a := by
  have w32 (q : Mem) (b : Nat) (v : BitVec 32) (lo : 1624172 ≤ b) :
      (q.write32 b v).load32 a = q.load32 a :=
    load32_after_write32_away _ _ _ _ (Or.inl (by omega))
  have w64 (q : Mem) :
      (q.write64 1624644 18446744073709551615#64).load32 a = q.load32 a := by
    by_cases fits : a+4 ≤ q.size
    · rw [Mem.load32_eq_some (by simpa only [Mem.size_write64] using fits),
          Mem.load32_eq_some fits, Mem.read32_write64_disjoint (Or.inl (by omega))]
    · rw [Mem.load32_eq_none (by rw [Mem.size_write64]; omega), Mem.load32_eq_none (by omega)]
  simp (disch := decide) only [topReady, coldBins, binBatch, prepare, BitVec.reduceAdd,
    BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, w32, w64]

theorem cold_segment_limit (m : Mem) (fit : 1638352 ≤ m.size) :
    (coldBins (prepare m)).load32 1624648 = some 4294967295#32 := by
  have fields (q : Mem) (b : Nat) (v : BitVec 32) (apart : 1624652 ≤ b ∨ b+4 ≤ 1624648) :
      (q.write32 b v).load32 1624648 = q.load32 1624648 :=
    load32_after_write32_away _ _ _ _ apart
  have upper (q : Mem) (h : 1624652 ≤ q.size) :
      (q.write64 1624644 18446744073709551615#64).load32 1624648 = some 4294967295#32 := by
    have written (k : Nat) (h4 : k < 8) :
        (q.write64 1624644 18446744073709551615#64).bytes.get! (1624644 + k) =
          UInt8.ofNat (18446744073709551615 / 256^k % 256) :=
      Mem.get!_writeLE_in _ _ _ _ _ h h4
    rw [Mem.load32_eq]
    simp only [Mem.load32Impl, Mem.size_write64, h, ↓reduceIte, Mem.readLE]
    rw [show 1624648 = 1624644+4 from rfl, written 4 (by decide),
        show 1624648+1 = 1624644+5 from rfl, written 5 (by decide),
        show 1624648+1+1 = 1624644+6 from rfl, written 6 (by decide),
        show 1624648+1+1+1 = 1624644+7 from rfl, written 7 (by decide)]
    rfl
  simp (disch := decide) only [coldBins, binBatch, prepare, BitVec.reduceAdd,
    BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, fields]
  exact upper _ (by rw [Mem.size_write32]; omega)

theorem initialized_topsize (m : Mem) (fit : 1638352 ≤ m.size) :
    (topReady m).load32 1624172 = some 13680#32 := by
  unfold topReady
  rw [load32_after_write32_away _ _ _ _ (Or.inl (by decide))]
  rw [Mem.load32_eq_some (by simp only [Mem.size_write32]; omega),
      Mem.read32_write32_same (by simp only [Mem.size_write32]; omega)]

#print axioms initialized_bitmap_words
#print axioms cold_segment_limit
#print axioms initialized_topsize
/-- Actual first malloc from a cold, initialized heap. All exact stores,
    bin iterations, checks and splits are inside the proof; no replacement
    allocator or assumed successful return is used. -/
theorem first_malloc_returns_actual_pointer {σ : Type} (host : Host σ) (fuel : Nat)
    (m : Mem) (w : World σ) (g1 : BitVec 32) (fit : 1638352 ≤ m.size)
    (cold : m.load32 1624184 = some 0#32) (unmarked : m.load32 1624632 = some 0#32)
    (small : m.load32 1624160 = some 0#32) (tree : m.load32 1624164 = some 0#32)
    (dv : m.load32 1624168 = some 0#32) :
    Coreutils.f813 host (fuel+10) m w 1048352#32 g1 4#32 =
    .ok [.i32 1624672#32] ⟨splitFirst (topReady (coldBins (prepare m))), [.i32 1048352#32, .i32 g1], w⟩ := by
  have size0 : (coldBins (prepare m)).size = m.size := by
    simp only [coldBins, binBatch, prepare, Mem.size_write32, Mem.size_write64]
  have size1 : (topReady (coldBins (prepare m))).size = m.size := by
    simpa only [topReady, Mem.size_write32] using size0
  have hzero (a : Nat) (hi : a+4 ≤ 1624172) (h : m.load32 a = some 0#32) :
      (topReady (coldBins (prepare m))).load32 a = some 0#32 :=
    (initialized_bitmap_words _ _ hi).trans h
  have top := initialized_topsize (coldBins (prepare m)) (by rw [size0]; exact fit)
  have body : Coreutils.f814 host (fuel+9) m w 1048352#32 g1 4#32 =
      .ok [.i32 1624672#32]
        ⟨splitFirst (topReady (coldBins (prepare m))), [.i32 1048352#32, .i32 g1], w⟩ := by
    rw [cold_setup_from_four_byte_request _ _ _ _ _ cold unmarked (by omega),
        installs_actual_top_chunk _ _ _ _ _ (by rw [size0]; exact fit) (cold_segment_limit m fit)]
    exact top_split_returns_first _ _ _ _ _
      (hzero _ (by decide) small) (hzero _ (by decide) tree)
      (hzero _ (by decide) dv) top (by rw [size1]; omega)
  change Coreutils.f813 host ((fuel+9)+1) m w 1048352#32 g1 4#32 = _
  rw [Coreutils.f813.eq_succ, Coreutils.f813.n0.eq, body]
  simp only [callRetK, decodeTuple, decodeVal]

#print axioms first_malloc_returns_actual_pointer
/-- Warm allocator path for a sixteen-byte chunk (the class used by the
    4-, 12- and 3-byte startup requests). Empty other bins and all bounds are
    explicit; this does not claim arbitrary allocation succeeds. -/
theorem warm_top_split_16 {σ : Type} (host : Host σ) (fuel : Nat)
    (m m1 m2 m3 m4 : Mem) (w : World σ) (g1 request top cap : BitVec 32)
    (reqSmall : BitVec.ult 236#32 request = false)
    (class16 : (if BitVec.ult request 11#32 then 16#32 else (request + 19#32) &&& 496#32) = 16#32)
    (topNonzero : top ≠ 0#32)
    (hTop : m.load32 1624184 = some top)
    (small : m.load32 1624160 = some 0#32)
    (tree : m.load32 1624164 = some 0#32)
    (dv : m.load32 1624168 = some 0#32)
    (topsize : m.load32 1624172 = some cap)
    (room : BitVec.ule cap 16#32 = false)
    (s1 : m.store32 ((top+16#32).toNat+4) ((cap-16#32) ||| 1#32) = some m1)
    (s2 : m1.store32 1624184 (top+16#32) = some m2)
    (s3 : m2.store32 1624172 (cap-16#32) = some m3)
    (s4 : m3.store32 (top.toNat+4) 19#32 = some m4) :
    Coreutils.f814 host (fuel+1) m w 1048352#32 g1 request =
      .ok [.i32 (top+8#32)] ⟨m4, [.i32 1048352#32, .i32 g1], w⟩ := by
  have notZero : (top == 0#32) = false := beq_eq_false_iff_ne.mpr topNonzero
  have actual16 : (bif ((bif BitVec.ult request 11#32 then 1#32 else 0#32) == 0#32)
      then (request + 19#32) &&& 496#32 else 16#32) = 16#32 := by
    cases h : BitVec.ult request 11#32 <;>
      simpa [h, I32.ofBool, I32.isZero_eq] using class16
  rw [Coreutils.f814.eq_succ, Coreutils.f814.n0.eq]
  simp only [Coreutils.f814.n1.eq, Coreutils.f814.n4.eq, Coreutils.f814.n11.eq,
     Coreutils.f814.n9.eq, Coreutils.f814.n16.eq, Coreutils.f814.n14.eq,
     actual16, reqSmall, I32.ofBool, I32.isZero_eq, BitVec.reduceBEq, Bool.cond_true, Bool.cond_false,
     BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.zero_add, Nat.add_zero,
     BitVec.reduceAdd, BitVec.reduceSub, BitVec.reduceOr, BitVec.reduceAnd,
     optK, hTop, notZero, small, tree, dv, topsize, room, s1, s2, s3, s4,
     show I32.shrU 16#32 3#32 = 2#32 from by decide,
     show I32.shrU 0#32 2#32 = 0#32 from by decide,
     show BitVec.ule 16#32 0#32 = false from by decide,
     show BitVec.ult 0#32 16#32 = true from by decide]

#print axioms warm_top_split_16
theorem load32_written_exact (m : Mem) (a : Nat) (v : BitVec 32) (fit : a+4 ≤ m.size) :
    (m.write32 a v).load32 a = some v := by
  rw [Mem.load32_eq_some (by simpa only [Mem.size_write32] using fit), Mem.read32_write32_same fit]

def splitSecond (m : Mem) : Mem :=
  let m1 := m.write32 1624700 13649#32
  let m2 := m1.write32 1624184 1624696#32
  let m3 := m2.write32 1624172 13648#32
  m3.write32 1624684 19#32

/-- The second actual argv allocation uses the resulting warm top chunk.
It returns the distinct, in-bounds buffer that receives the three argv bytes and NUL. -/
theorem second_malloc_returns_actual_pointer {σ : Type} (host : Host σ) (fuel : Nat)
    (m : Mem) (w : World σ) (g1 : BitVec 32) (fit : 1638352 ≤ m.size)
    (small : m.load32 1624160 = some 0#32) (tree : m.load32 1624164 = some 0#32)
    (dv : m.load32 1624168 = some 0#32) :
    let before := splitFirst (topReady (coldBins (prepare m)))
    Coreutils.f813 host (fuel+2) before w 1048352#32 g1 4#32 =
      .ok [.i32 1624688#32] ⟨splitSecond before, [.i32 1048352#32, .i32 g1], w⟩ := by
  let start := topReady (coldBins (prepare m))
  let before := splitFirst start
  let m1 := before.write32 1624700 13649#32
  let m2 := m1.write32 1624184 1624696#32
  let m3 := m2.write32 1624172 13648#32
  have sz : start.size = m.size := by
    simp only [start, topReady, coldBins, binBatch, prepare, Mem.size_write32, Mem.size_write64]
  have sz' : before.size = m.size := by simpa only [before, splitFirst, Mem.size_write32] using sz
  have keep (a : Nat) (hi : a+4 ≤ 1624172) (isZero : m.load32 a = some 0#32) :
      before.load32 a = some 0#32 := by
    have above (q : Mem) (b : Nat) (v : BitVec 32) (lo : 1624172 ≤ b) :
        (q.write32 b v).load32 a = q.load32 a := load32_after_write32_away _ _ _ _ (Or.inl (by omega))
    simp (disch := decide) only [before, splitFirst, above]
    exact (initialized_bitmap_words m a hi).trans isZero
  have top : before.load32 1624184 = some 1624680#32 := by
    unfold before splitFirst
    rw [load32_after_write32_away _ _ _ _ (Or.inl (by decide)),
        load32_after_write32_away _ _ _ _ (Or.inr (by decide))]
    exact load32_written_exact _ _ _ (by rw [Mem.size_write32, sz]; omega)
  have cap : before.load32 1624172 = some 13664#32 := by
    unfold before splitFirst
    rw [load32_after_write32_away _ _ _ _ (Or.inl (by decide))]
    exact load32_written_exact _ _ _ (by rw [Mem.size_write32, Mem.size_write32, sz]; omega)
  have size1 : m1.size = m.size := by simpa only [m1, Mem.size_write32] using sz'
  have size2 : m2.size = m.size := by simpa only [m2, Mem.size_write32] using size1
  have size3 : m3.size = m.size := by simpa only [m3, Mem.size_write32] using size2
  have first : before.store32 1624700 13649#32 = some m1 :=
    Mem.store32_eq_some (by rw [sz']; omega)
  have second : m1.store32 1624184 1624696#32 = some m2 :=
    Mem.store32_eq_some (by rw [size1]; omega)
  have third : m2.store32 1624172 13648#32 = some m3 :=
    Mem.store32_eq_some (by rw [size2]; omega)
  have fourth : m3.store32 1624684 19#32 = some (splitSecond before) :=
    Mem.store32_eq_some (by rw [size3]; omega)
  have run := warm_top_split_16 host fuel before m1 m2 m3 (splitSecond before) w g1
    4#32 1624680#32 13664#32 (by decide) (by decide) (by decide) top
    (keep _ (by decide) small) (keep _ (by decide) tree) (keep _ (by decide) dv)
    cap (by decide) first second third fourth
  change Coreutils.f813 host ((fuel+1)+1) before w 1048352#32 g1 4#32 = _
  rw [Coreutils.f813.eq_succ, Coreutils.f813.n0.eq, run]
  simp only [BitVec.reduceAdd, callRetK, decodeTuple, decodeVal]
  all_goals rfl

#print axioms second_malloc_returns_actual_pointer
/-- Warm allocator path for a sixteen-byte chunk (the class used by the
    4-, 12- and 3-byte startup requests). Empty other bins and all bounds are
    explicit; this does not claim arbitrary allocation succeeds. -/
theorem warm_top_split_16_at_stack {σ : Type} (host : Host σ) (fuel : Nat)
    (m m1 m2 m3 m4 : Mem) (w : World σ) (sp g1 request top cap : BitVec 32)
    (reqSmall : BitVec.ult 236#32 request = false)
    (class16 : (if BitVec.ult request 11#32 then 16#32 else (request + 19#32) &&& 496#32) = 16#32)
    (topNonzero : top ≠ 0#32)
    (hTop : m.load32 1624184 = some top)
    (small : m.load32 1624160 = some 0#32)
    (tree : m.load32 1624164 = some 0#32)
    (dv : m.load32 1624168 = some 0#32)
    (topsize : m.load32 1624172 = some cap)
    (room : BitVec.ule cap 16#32 = false)
    (s1 : m.store32 ((top+16#32).toNat+4) ((cap-16#32) ||| 1#32) = some m1)
    (s2 : m1.store32 1624184 (top+16#32) = some m2)
    (s3 : m2.store32 1624172 (cap-16#32) = some m3)
    (s4 : m3.store32 (top.toNat+4) 19#32 = some m4) :
    Coreutils.f814 host (fuel+1) m w sp g1 request =
      .ok [.i32 (top+8#32)] ⟨m4, [.i32 sp, .i32 g1], w⟩ := by
  have notZero : (top == 0#32) = false := beq_eq_false_iff_ne.mpr topNonzero
  have actual16 : (bif ((bif BitVec.ult request 11#32 then 1#32 else 0#32) == 0#32)
      then (request + 19#32) &&& 496#32 else 16#32) = 16#32 := by
    cases h : BitVec.ult request 11#32 <;>
      simpa [h, I32.ofBool, I32.isZero_eq] using class16
  have spBack : sp - 16#32 + 16#32 = sp := by bv_decide
  rw [Coreutils.f814.eq_succ, Coreutils.f814.n0.eq]
  simp only [Coreutils.f814.n1.eq, Coreutils.f814.n4.eq, Coreutils.f814.n11.eq,
     Coreutils.f814.n9.eq, Coreutils.f814.n16.eq, Coreutils.f814.n14.eq,
     actual16, reqSmall, I32.ofBool, I32.isZero_eq, BitVec.reduceBEq, Bool.cond_true, Bool.cond_false,
     BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.zero_add, Nat.add_zero,
     BitVec.reduceAdd, BitVec.reduceSub, BitVec.reduceOr, BitVec.reduceAnd,
     optK, hTop, notZero, small, tree, dv, topsize, room, s1, s2, s3, s4, spBack,
     show I32.shrU 16#32 3#32 = 2#32 from by decide,
     show I32.shrU 0#32 2#32 = 0#32 from by decide,
     show BitVec.ule 16#32 0#32 = false from by decide,
     show BitVec.ult 0#32 16#32 = true from by decide]

#print axioms warm_top_split_16_at_stack
def splitWarm16 (m : Mem) (top cap : BitVec 32) : Mem :=
  let m1 := m.write32 ((top+16#32).toNat+4) ((cap-16#32) ||| 1#32)
  let m2 := m1.write32 1624184 (top+16#32)
  let m3 := m2.write32 1624172 (cap-16#32)
  m3.write32 (top.toNat+4) 19#32

theorem warm_malloc_with_room {σ : Type} (host : Host σ) (fuel : Nat)
    (m : Mem) (w : World σ) (sp g1 request top cap : BitVec 32)
    (reqSmall : BitVec.ult 236#32 request = false)
    (class16 : (if BitVec.ult request 11#32 then 16#32 else (request + 19#32) &&& 496#32) = 16#32)
    (topNonzero : top ≠ 0#32)
    (hTop : m.load32 1624184 = some top)
    (small : m.load32 1624160 = some 0#32)
    (tree : m.load32 1624164 = some 0#32)
    (dv : m.load32 1624168 = some 0#32)
    (topsize : m.load32 1624172 = some cap)
    (room : BitVec.ule cap 16#32 = false)
    (headFits : top.toNat+8 ≤ m.size)
    (tailFits : (top+16#32).toNat+8 ≤ m.size)
    (metaFits : 1624188 ≤ m.size) :
    Coreutils.f813 host (fuel+2) m w sp g1 request =
      .ok [.i32 (top+8#32)] ⟨splitWarm16 m top cap, [.i32 sp, .i32 g1], w⟩ := by
  let m1 := m.write32 ((top+16#32).toNat+4) ((cap-16#32) ||| 1#32)
  let m2 := m1.write32 1624184 (top+16#32)
  let m3 := m2.write32 1624172 (cap-16#32)
  have s1 : m.store32 ((top+16#32).toNat+4) ((cap-16#32) ||| 1#32) = some m1 :=
    Mem.store32_eq_some (by omega)
  have s2 : m1.store32 1624184 (top+16#32) = some m2 :=
    Mem.store32_eq_some (by simp only [m1, Mem.size_write32]; omega)
  have s3 : m2.store32 1624172 (cap-16#32) = some m3 :=
    Mem.store32_eq_some (by simp only [m1,m2, Mem.size_write32]; omega)
  have s4 : m3.store32 (top.toNat+4) 19#32 = some (splitWarm16 m top cap) :=
    Mem.store32_eq_some (by simp only [m1,m2,m3, Mem.size_write32]; omega)
  have inner := warm_top_split_16_at_stack host fuel m m1 m2 m3 (splitWarm16 m top cap) w
    sp g1 request top cap reqSmall class16 topNonzero hTop small tree dv topsize room s1 s2 s3 s4
  change Coreutils.f813 host ((fuel+1)+1) m w sp g1 request = _
  rw [Coreutils.f813.eq_succ, Coreutils.f813.n0.eq, inner]
  simp only [callRetK, decodeTuple, decodeVal]

#print axioms warm_malloc_with_room
end CatFirstAllocation
