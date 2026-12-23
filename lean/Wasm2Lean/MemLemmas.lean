/-
  Wasm2Lean.MemLemmas — a lemma library for the linear memory.

  The trusted definitions (`Wasm2Lean.Memory`) describe a memory as a byte array with
  partial, sealed operations (`load32`, `store32`, ...).  This file gives the view one
  reasons with:

  * `m.byte a`            the byte at an address (0 outside the memory)
  * `m.read32 a`, `m.write32 a v`, ...   total reads and writes;
    `load32_eq_some`, `store32_eq_some` connect them to the partial operations
  * read-over-write: `read32_write32_same`, `read32_write8_disjoint`, ... (every pair of
    widths), `byte_write32_of_disjoint`, commutation of disjoint writes
  * frames: `EqOn P m m'` (same size, same bytes wherever `P`), `EqAbove s`, `EqOutside lo hi`
  * `grown`, `filled`, `copied` with their byte-level descriptions
  * typed views: `m.u8s a n`, `m.u16s a n`, `m.u32s a n`, `m.u64s a n` (arrays), with
    `getElem`, update-in-place and frame lemmas

  Nothing here is trusted, and nothing uses an axiom beyond Lean's three standard ones.
  The typed families are stamped out for the four access widths; the file is generated
  by `lean/tools/gen_memlemmas.py` and committed.
-/
import Wasm2Lean.MemCore
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace Wasm2Lean
namespace Mem

/-! ### bytes -/

/-- the byte at address `a`; 0 outside the memory -/
def byte (m : Mem) (a : Nat) : UInt8 := m.bytes.get! a

theorem byte_of_size_le {m : Mem} {a : Nat} (h : m.size ≤ a) : m.byte a = 0 := ba_get!_of_le _ _ h

/-- two memories with the same size, page limit and bytes are equal -/
theorem ext_of_bytes {m₁ m₂ : Mem} (hs : m₁.size = m₂.size) (hp : m₁.maxPages = m₂.maxPages)
    (h : ∀ a, a < m₁.size → m₁.byte a = m₂.byte a) : m₁ = m₂ := by
  cases m₁ with
  | mk b₁ p₁ =>
    cases m₂ with
    | mk b₂ p₂ =>
      have e1 : b₁ = b₂ := ba_ext _ _ hs h
      have e2 : p₁ = p₂ := hp
      rw [e1, e2]

/-! ### reads and writes of `n` bytes (little-endian, total) -/

/-- the `n` bytes at `a` as a number -/
def readN (m : Mem) (a n : Nat) : Nat := readLE m.bytes a n
/-- write the low `n` bytes of `v` at `a` (bytes outside the memory are dropped) -/
def writeN (m : Mem) (a n v : Nat) : Mem := ⟨writeLE m.bytes a n v, m.maxPages⟩

@[simp] theorem size_writeN (m : Mem) (a n v : Nat) : (m.writeN a n v).size = m.size := size_writeLE _ _ _ _
@[simp] theorem maxPages_writeN (m : Mem) (a n v : Nat) : (m.writeN a n v).maxPages = m.maxPages := rfl
@[simp] theorem pages_writeN (m : Mem) (a n v : Nat) : (m.writeN a n v).pages = m.pages := by
  simp only [pages]; exact congrArg (· / pageSize) (size_writeLE _ _ _ _)

theorem byte_writeN_of_disjoint (m : Mem) (a n v j : Nat) (h : j < a ∨ a + n ≤ j) :
    (m.writeN a n v).byte j = m.byte j := by
  cases h with
  | inl h => exact get!_writeLE_of_lt _ _ _ _ _ h
  | inr h => exact get!_writeLE_of_ge _ _ _ _ _ h

theorem byte_writeN_in (m : Mem) (a n v i : Nat) (h : a + n ≤ m.size) (hi : i < n) :
    (m.writeN a n v).byte (a + i) = UInt8.ofNat (v / 256 ^ i % 256) := get!_writeLE_in _ _ _ _ _ h hi

theorem readN_lt (m : Mem) (a n : Nat) : m.readN a n < 256 ^ n := readLE_lt _ _ _

theorem readN_congr {m m' : Mem} {a n : Nat} (h : ∀ i, i < n → m.byte (a + i) = m'.byte (a + i)) :
    m.readN a n = m'.readN a n := readLE_congr _ _ _ _ h

theorem readN_writeN_same (m : Mem) (a n v : Nat) (h : a + n ≤ m.size) :
    (m.writeN a n v).readN a n = v % 256 ^ n := readLE_writeLE_same _ _ _ _ h

theorem readN_writeN_disjoint (m : Mem) (a n b k v : Nat) (h : a + n ≤ b ∨ b + k ≤ a) :
    (m.writeN b k v).readN a n = m.readN a n := readLE_writeLE_disjoint _ _ _ _ _ _ h

/-- every byte after a write -/
theorem byte_writeN (m : Mem) (a n v j : Nat) :
    (m.writeN a n v).byte j =
      if a ≤ j ∧ j < a + n ∧ j < m.size then UInt8.ofNat (v / 256 ^ (j - a) % 256) else m.byte j :=
  get!_writeLE _ _ _ _ _

theorem writeN_comm (m : Mem) (a n v b k w : Nat) (h : a + n ≤ b ∨ b + k ≤ a) :
    (m.writeN a n v).writeN b k w = (m.writeN b k w).writeN a n v := by
  apply ext_of_bytes (by simp) (by simp)
  intro j _
  simp only [byte_writeN, size_writeN]
  by_cases h1 : a ≤ j ∧ j < a + n ∧ j < m.size
  · rw [if_neg (show ¬ (b ≤ j ∧ j < b + k ∧ j < m.size) by omega), if_pos h1, if_pos h1]
  · rw [if_neg h1, if_neg h1]

/-- a write that is overwritten is forgotten -/
theorem writeN_writeN_same (m : Mem) (a n v w : Nat) : (m.writeN a n v).writeN a n w = m.writeN a n w := by
  apply ext_of_bytes (by simp) (by simp)
  intro j _
  simp only [byte_writeN, size_writeN]
  by_cases h1 : a ≤ j ∧ j < a + n ∧ j < m.size
  · rw [if_pos h1, if_pos h1]
  · rw [if_neg h1, if_neg h1, if_neg h1]

/-! ### frames -/

/-- `m'` has the size and page limit of `m` and the same byte at every address satisfying `P` -/
structure EqOn (P : Nat → Prop) (m m' : Mem) : Prop where
  size : m'.size = m.size
  maxPages : m'.maxPages = m.maxPages
  byte : ∀ a, P a → m'.byte a = m.byte a

/-- same bytes at every address `≥ s`: what a callee that only uses its own stack frame leaves -/
abbrev EqAbove (s : Nat) (m m' : Mem) : Prop := EqOn (fun a => s ≤ a) m m'
/-- same bytes outside `[lo, hi)` -/
abbrev EqOutside (lo hi : Nat) (m m' : Mem) : Prop := EqOn (fun a => a < lo ∨ hi ≤ a) m m'

theorem EqOn.refl (P : Nat → Prop) (m : Mem) : EqOn P m m := ⟨rfl, rfl, fun _ _ => rfl⟩
theorem EqOn.trans {P : Nat → Prop} {m₁ m₂ m₃ : Mem} (h₁ : EqOn P m₁ m₂) (h₂ : EqOn P m₂ m₃) : EqOn P m₁ m₃ :=
  ⟨h₂.size.trans h₁.size, h₂.maxPages.trans h₁.maxPages, fun a ha => (h₂.byte a ha).trans (h₁.byte a ha)⟩
theorem EqOn.mono {P Q : Nat → Prop} {m m' : Mem} (h : EqOn P m m') (hq : ∀ a, Q a → P a) : EqOn Q m m' :=
  ⟨h.size, h.maxPages, fun a ha => h.byte a (hq a ha)⟩
theorem EqOn.symm {P : Nat → Prop} {m m' : Mem} (h : EqOn P m m') : EqOn P m' m :=
  ⟨h.size.symm, h.maxPages.symm, fun a ha => (h.byte a ha).symm⟩
/-- equal everywhere means equal -/
theorem EqOn.eq {m m' : Mem} (h : EqOn (fun _ => True) m m') : m' = m :=
  ext_of_bytes h.size h.maxPages (fun a _ => h.byte a trivial)

theorem EqOn.writeN {P : Nat → Prop} (m : Mem) (a n v : Nat) (h : ∀ j, a ≤ j → j < a + n → ¬ P j) :
    EqOn P m (m.writeN a n v) :=
  ⟨by simp, by simp, fun j hj => byte_writeN_of_disjoint _ _ _ _ _ (by
    by_cases h1 : j < a
    · exact Or.inl h1
    · by_cases h2 : a + n ≤ j
      · exact Or.inr h2
      · exact absurd hj (h j (by omega) (by omega)))⟩

theorem EqOn.readN {P : Nat → Prop} {m m' : Mem} (h : EqOn P m m') (a n : Nat) (hp : ∀ i, i < n → P (a + i)) :
    m'.readN a n = m.readN a n := readN_congr (fun i hi => h.byte _ (hp i hi))

theorem EqAbove.writeN (m : Mem) (s a n v : Nat) (h : a + n ≤ s) : EqAbove s m (m.writeN a n v) :=
  EqOn.writeN m a n v (fun j _ h2 h3 => by have : s ≤ j := h3; omega)
theorem EqAbove.mono {s s' : Nat} {m m' : Mem} (h : EqAbove s m m') (hs : s ≤ s') : EqAbove s' m m' :=
  EqOn.mono h (fun a (ha : s' ≤ a) => show s ≤ a by omega)
theorem EqOutside.writeN (m : Mem) (lo hi a n v : Nat) (h1 : lo ≤ a) (h2 : a + n ≤ hi) :
    EqOutside lo hi m (m.writeN a n v) :=
  EqOn.writeN m a n v (fun j h3 h4 h5 => by cases h5 <;> omega)

/-! ### grow, fill, copy -/

/-- the memory after a successful `memory.grow n` -/
def grown (m : Mem) (n : Nat) : Mem := ⟨m.bytes ++ ByteArray.mk (Array.replicate (n * pageSize) 0), m.maxPages⟩

theorem grow_eq_some {m : Mem} {n : Nat} (h : m.pages + n ≤ m.maxPages) : m.grow n = some (m.grown n) := by
  rw [grow_eq, growImpl, if_pos h]; rfl
theorem grow_eq_none {m : Mem} {n : Nat} (h : m.maxPages < m.pages + n) : m.grow n = none := by
  rw [grow_eq, growImpl, if_neg (by omega)]
theorem grow_eq_some_iff {m m' : Mem} {n : Nat} : m.grow n = some m' ↔ m.pages + n ≤ m.maxPages ∧ m' = m.grown n := by
  by_cases h : m.pages + n ≤ m.maxPages
  · rw [grow_eq_some h]; constructor
    · intro e; exact ⟨h, (Option.some.inj e).symm⟩
    · intro e; rw [e.2]
  · rw [grow_eq_none (by omega)]; constructor
    · intro e; cases e
    · intro e; exact absurd e.1 h
@[simp] theorem size_grown (m : Mem) (n : Nat) : (m.grown n).size = m.size + n * pageSize := by
  show (m.bytes ++ ByteArray.mk (Array.replicate (n * pageSize) 0)).size = m.bytes.size + n * pageSize
  rw [ByteArray.size_append]
  show m.bytes.size + (Array.replicate (n * pageSize) (0 : UInt8)).size = _
  rw [Array.size_replicate]
@[simp] theorem maxPages_grown (m : Mem) (n : Nat) : (m.grown n).maxPages = m.maxPages := rfl
/-- growing keeps every byte: the new bytes are zero, as is every byte outside a memory -/
theorem byte_grown (m : Mem) (n a : Nat) : (m.grown n).byte a = m.byte a := by
  cases m with
  | mk b p =>
    cases b with
    | mk d =>
      simp only [byte, grown, ba_get!, ByteArray.data_append, Array.getElem?_append]
      by_cases h : a < d.size
      · simp [h]
      · simp only [h, if_false, Array.getElem?_eq_none (show d.size ≤ a by omega)]
        by_cases h2 : a - d.size < n * pageSize
        · simp [Array.getElem?_replicate, h2]
        · simp [Array.getElem?_replicate, h2]

/-- the memory after a successful `memory.fill` -/
def filled (m : Mem) (d : Nat) (v : BitVec 32) (n : Nat) : Mem :=
  ⟨fillBytes m.bytes d (UInt8.ofNat (v.toNat % 256)) n, m.maxPages⟩
theorem fill_eq_some {m : Mem} {d n : Nat} {v : BitVec 32} (h : d + n ≤ m.size) :
    m.fill d v n = some (m.filled d v n) := by
  rw [fill_eq, fillImpl, if_pos h]; rfl
theorem fill_eq_none {m : Mem} {d n : Nat} {v : BitVec 32} (h : m.size < d + n) : m.fill d v n = none := by
  rw [fill_eq, fillImpl, if_neg (by omega)]
@[simp] theorem size_filled (m : Mem) (d : Nat) (v : BitVec 32) (n : Nat) : (m.filled d v n).size = m.size :=
  size_fillBytes _ _ _ _
@[simp] theorem maxPages_filled (m : Mem) (d : Nat) (v : BitVec 32) (n : Nat) : (m.filled d v n).maxPages = m.maxPages := rfl
theorem byte_filled (m : Mem) (d : Nat) (v : BitVec 32) (n j : Nat) (h : d + n ≤ m.size) :
    (m.filled d v n).byte j = if d ≤ j ∧ j < d + n then UInt8.ofNat (v.toNat % 256) else m.byte j :=
  get!_fillBytes _ _ _ _ _ h

/-- the memory after a successful `memory.copy` (the source is read before anything is written) -/
def copied (m : Mem) (d s n : Nat) : Mem := ⟨m.bytes.copySlice s m.bytes d n, m.maxPages⟩
theorem copy_eq_some {m : Mem} {d s n : Nat} (hs : s + n ≤ m.size) (hd : d + n ≤ m.size) :
    m.copy d s n = some (m.copied d s n) := by
  rw [copy_eq, copyImpl, if_pos ⟨hs, hd⟩]; rfl
theorem copy_eq_none {m : Mem} {d s n : Nat} (h : m.size < s + n ∨ m.size < d + n) : m.copy d s n = none := by
  rw [copy_eq, copyImpl, if_neg (by omega)]
theorem size_copied (m : Mem) (d s n : Nat) (hs : s + n ≤ m.size) (hd : d + n ≤ m.size) :
    (m.copied d s n).size = m.size := size_copySlice _ _ _ _ hs hd
@[simp] theorem maxPages_copied (m : Mem) (d s n : Nat) : (m.copied d s n).maxPages = m.maxPages := rfl
theorem byte_copied (m : Mem) (d s n j : Nat) (hs : s + n ≤ m.size) (hd : d + n ≤ m.size) :
    (m.copied d s n).byte j = if d ≤ j ∧ j < d + n then m.byte (s + (j - d)) else m.byte j :=
  get!_copySlice _ _ _ _ _ hs hd

/-! ### 8-bit accesses -/

/-- the 8-bit value at `a` (total; meaningful when `a + 1 ≤ m.size`) -/
def read8 (m : Mem) (a : Nat) : BitVec 8 := BitVec.ofNat 8 (m.readN a 1)
/-- the memory with `v` written at `a` -/
def write8 (m : Mem) (a : Nat) (v : BitVec 8) : Mem := m.writeN a 1 v.toNat

theorem load8_eq_some {m : Mem} {a : Nat} (h : a + 1 ≤ m.size) : m.load8 a = some (m.read8 a) := by
  rw [load8_eq, load8Impl, if_pos h]; rfl
theorem load8_eq_none {m : Mem} {a : Nat} (h : m.size < a + 1) : m.load8 a = none := by
  rw [load8_eq, load8Impl, if_neg (by omega)]
theorem load8_eq_some_iff {m : Mem} {a : Nat} {v : BitVec 8} :
    m.load8 a = some v ↔ a + 1 ≤ m.size ∧ m.read8 a = v := by
  by_cases h : a + 1 ≤ m.size
  · rw [load8_eq_some h]; constructor
    · intro e; exact ⟨h, Option.some.inj e⟩
    · intro e; rw [e.2]
  · rw [load8_eq_none (by omega)]; constructor
    · intro e; cases e
    · intro e; exact absurd e.1 h
theorem store8_eq_some {m : Mem} {a : Nat} {v : BitVec 8} (h : a + 1 ≤ m.size) :
    m.store8 a v = some (m.write8 a v) := by
  rw [store8_eq, store8Impl, if_pos h]; rfl
theorem store8_eq_none {m : Mem} {a : Nat} {v : BitVec 8} (h : m.size < a + 1) : m.store8 a v = none := by
  rw [store8_eq, store8Impl, if_neg (by omega)]
theorem store8_eq_some_iff {m m' : Mem} {a : Nat} {v : BitVec 8} :
    m.store8 a v = some m' ↔ a + 1 ≤ m.size ∧ m' = m.write8 a v := by
  by_cases h : a + 1 ≤ m.size
  · rw [store8_eq_some h]; constructor
    · intro e; exact ⟨h, (Option.some.inj e).symm⟩
    · intro e; rw [e.2]
  · rw [store8_eq_none (by omega)]; constructor
    · intro e; cases e
    · intro e; exact absurd e.1 h

@[simp] theorem size_write8 (m : Mem) (a : Nat) (v : BitVec 8) : (m.write8 a v).size = m.size := size_writeN _ _ _ _
@[simp] theorem maxPages_write8 (m : Mem) (a : Nat) (v : BitVec 8) : (m.write8 a v).maxPages = m.maxPages := maxPages_writeN _ _ _ _
@[simp] theorem pages_write8 (m : Mem) (a : Nat) (v : BitVec 8) : (m.write8 a v).pages = m.pages := pages_writeN _ _ _ _

theorem read8_write8_same {m : Mem} {a : Nat} {v : BitVec 8} (h : a + 1 ≤ m.size) :
    (m.write8 a v).read8 a = v := by
  simp only [read8, write8, readN_writeN_same _ _ _ _ h]
  apply BitVec.eq_of_toNat_eq
  have := v.isLt
  simp only [BitVec.toNat_ofNat]
  omega
theorem byte_write8_of_disjoint {m : Mem} {a j : Nat} {v : BitVec 8} (h : j < a ∨ a + 1 ≤ j) :
    (m.write8 a v).byte j = m.byte j := byte_writeN_of_disjoint _ _ _ _ _ h
theorem read8_congr {m m' : Mem} {a : Nat} (h : ∀ i, i < 1 → m.byte (a + i) = m'.byte (a + i)) :
    m.read8 a = m'.read8 a := by
  simp only [read8, readN_congr h]
theorem EqOn.read8 {P : Nat → Prop} {m m' : Mem} (h : EqOn P m m') (a : Nat) (hp : ∀ i, i < 1 → P (a + i)) :
    m'.read8 a = m.read8 a := by
  simp only [Mem.read8, h.readN a 1 hp]
theorem EqAbove.read8 {s : Nat} {m m' : Mem} (h : EqAbove s m m') {a : Nat} (ha : s ≤ a) :
    m'.read8 a = m.read8 a := EqOn.read8 h a (fun i _ => show s ≤ a + i by omega)
theorem EqAbove.write8 (m : Mem) {s a : Nat} (v : BitVec 8) (h : a + 1 ≤ s) : EqAbove s m (m.write8 a v) :=
  EqAbove.writeN m s a 1 v.toNat h
theorem EqOutside.write8 (m : Mem) {lo hi a : Nat} (v : BitVec 8) (h1 : lo ≤ a) (h2 : a + 1 ≤ hi) :
    EqOutside lo hi m (m.write8 a v) := EqOutside.writeN m lo hi a 1 v.toNat h1 h2

/-! ### 16-bit accesses -/

/-- the 16-bit value at `a` (total; meaningful when `a + 2 ≤ m.size`) -/
def read16 (m : Mem) (a : Nat) : BitVec 16 := BitVec.ofNat 16 (m.readN a 2)
/-- the memory with `v` written at `a` -/
def write16 (m : Mem) (a : Nat) (v : BitVec 16) : Mem := m.writeN a 2 v.toNat

theorem load16_eq_some {m : Mem} {a : Nat} (h : a + 2 ≤ m.size) : m.load16 a = some (m.read16 a) := by
  rw [load16_eq, load16Impl, if_pos h]; rfl
theorem load16_eq_none {m : Mem} {a : Nat} (h : m.size < a + 2) : m.load16 a = none := by
  rw [load16_eq, load16Impl, if_neg (by omega)]
theorem load16_eq_some_iff {m : Mem} {a : Nat} {v : BitVec 16} :
    m.load16 a = some v ↔ a + 2 ≤ m.size ∧ m.read16 a = v := by
  by_cases h : a + 2 ≤ m.size
  · rw [load16_eq_some h]; constructor
    · intro e; exact ⟨h, Option.some.inj e⟩
    · intro e; rw [e.2]
  · rw [load16_eq_none (by omega)]; constructor
    · intro e; cases e
    · intro e; exact absurd e.1 h
theorem store16_eq_some {m : Mem} {a : Nat} {v : BitVec 16} (h : a + 2 ≤ m.size) :
    m.store16 a v = some (m.write16 a v) := by
  rw [store16_eq, store16Impl, if_pos h]; rfl
theorem store16_eq_none {m : Mem} {a : Nat} {v : BitVec 16} (h : m.size < a + 2) : m.store16 a v = none := by
  rw [store16_eq, store16Impl, if_neg (by omega)]
theorem store16_eq_some_iff {m m' : Mem} {a : Nat} {v : BitVec 16} :
    m.store16 a v = some m' ↔ a + 2 ≤ m.size ∧ m' = m.write16 a v := by
  by_cases h : a + 2 ≤ m.size
  · rw [store16_eq_some h]; constructor
    · intro e; exact ⟨h, (Option.some.inj e).symm⟩
    · intro e; rw [e.2]
  · rw [store16_eq_none (by omega)]; constructor
    · intro e; cases e
    · intro e; exact absurd e.1 h

@[simp] theorem size_write16 (m : Mem) (a : Nat) (v : BitVec 16) : (m.write16 a v).size = m.size := size_writeN _ _ _ _
@[simp] theorem maxPages_write16 (m : Mem) (a : Nat) (v : BitVec 16) : (m.write16 a v).maxPages = m.maxPages := maxPages_writeN _ _ _ _
@[simp] theorem pages_write16 (m : Mem) (a : Nat) (v : BitVec 16) : (m.write16 a v).pages = m.pages := pages_writeN _ _ _ _

theorem read16_write16_same {m : Mem} {a : Nat} {v : BitVec 16} (h : a + 2 ≤ m.size) :
    (m.write16 a v).read16 a = v := by
  simp only [read16, write16, readN_writeN_same _ _ _ _ h]
  apply BitVec.eq_of_toNat_eq
  have := v.isLt
  simp only [BitVec.toNat_ofNat]
  omega
theorem byte_write16_of_disjoint {m : Mem} {a j : Nat} {v : BitVec 16} (h : j < a ∨ a + 2 ≤ j) :
    (m.write16 a v).byte j = m.byte j := byte_writeN_of_disjoint _ _ _ _ _ h
theorem read16_congr {m m' : Mem} {a : Nat} (h : ∀ i, i < 2 → m.byte (a + i) = m'.byte (a + i)) :
    m.read16 a = m'.read16 a := by
  simp only [read16, readN_congr h]
theorem EqOn.read16 {P : Nat → Prop} {m m' : Mem} (h : EqOn P m m') (a : Nat) (hp : ∀ i, i < 2 → P (a + i)) :
    m'.read16 a = m.read16 a := by
  simp only [Mem.read16, h.readN a 2 hp]
theorem EqAbove.read16 {s : Nat} {m m' : Mem} (h : EqAbove s m m') {a : Nat} (ha : s ≤ a) :
    m'.read16 a = m.read16 a := EqOn.read16 h a (fun i _ => show s ≤ a + i by omega)
theorem EqAbove.write16 (m : Mem) {s a : Nat} (v : BitVec 16) (h : a + 2 ≤ s) : EqAbove s m (m.write16 a v) :=
  EqAbove.writeN m s a 2 v.toNat h
theorem EqOutside.write16 (m : Mem) {lo hi a : Nat} (v : BitVec 16) (h1 : lo ≤ a) (h2 : a + 2 ≤ hi) :
    EqOutside lo hi m (m.write16 a v) := EqOutside.writeN m lo hi a 2 v.toNat h1 h2

/-! ### 32-bit accesses -/

/-- the 32-bit value at `a` (total; meaningful when `a + 4 ≤ m.size`) -/
def read32 (m : Mem) (a : Nat) : BitVec 32 := BitVec.ofNat 32 (m.readN a 4)
/-- the memory with `v` written at `a` -/
def write32 (m : Mem) (a : Nat) (v : BitVec 32) : Mem := m.writeN a 4 v.toNat

theorem load32_eq_some {m : Mem} {a : Nat} (h : a + 4 ≤ m.size) : m.load32 a = some (m.read32 a) := by
  rw [load32_eq, load32Impl, if_pos h]; rfl
theorem load32_eq_none {m : Mem} {a : Nat} (h : m.size < a + 4) : m.load32 a = none := by
  rw [load32_eq, load32Impl, if_neg (by omega)]
theorem load32_eq_some_iff {m : Mem} {a : Nat} {v : BitVec 32} :
    m.load32 a = some v ↔ a + 4 ≤ m.size ∧ m.read32 a = v := by
  by_cases h : a + 4 ≤ m.size
  · rw [load32_eq_some h]; constructor
    · intro e; exact ⟨h, Option.some.inj e⟩
    · intro e; rw [e.2]
  · rw [load32_eq_none (by omega)]; constructor
    · intro e; cases e
    · intro e; exact absurd e.1 h
theorem store32_eq_some {m : Mem} {a : Nat} {v : BitVec 32} (h : a + 4 ≤ m.size) :
    m.store32 a v = some (m.write32 a v) := by
  rw [store32_eq, store32Impl, if_pos h]; rfl
theorem store32_eq_none {m : Mem} {a : Nat} {v : BitVec 32} (h : m.size < a + 4) : m.store32 a v = none := by
  rw [store32_eq, store32Impl, if_neg (by omega)]
theorem store32_eq_some_iff {m m' : Mem} {a : Nat} {v : BitVec 32} :
    m.store32 a v = some m' ↔ a + 4 ≤ m.size ∧ m' = m.write32 a v := by
  by_cases h : a + 4 ≤ m.size
  · rw [store32_eq_some h]; constructor
    · intro e; exact ⟨h, (Option.some.inj e).symm⟩
    · intro e; rw [e.2]
  · rw [store32_eq_none (by omega)]; constructor
    · intro e; cases e
    · intro e; exact absurd e.1 h

@[simp] theorem size_write32 (m : Mem) (a : Nat) (v : BitVec 32) : (m.write32 a v).size = m.size := size_writeN _ _ _ _
@[simp] theorem maxPages_write32 (m : Mem) (a : Nat) (v : BitVec 32) : (m.write32 a v).maxPages = m.maxPages := maxPages_writeN _ _ _ _
@[simp] theorem pages_write32 (m : Mem) (a : Nat) (v : BitVec 32) : (m.write32 a v).pages = m.pages := pages_writeN _ _ _ _

theorem read32_write32_same {m : Mem} {a : Nat} {v : BitVec 32} (h : a + 4 ≤ m.size) :
    (m.write32 a v).read32 a = v := by
  simp only [read32, write32, readN_writeN_same _ _ _ _ h]
  apply BitVec.eq_of_toNat_eq
  have := v.isLt
  simp only [BitVec.toNat_ofNat]
  omega
theorem byte_write32_of_disjoint {m : Mem} {a j : Nat} {v : BitVec 32} (h : j < a ∨ a + 4 ≤ j) :
    (m.write32 a v).byte j = m.byte j := byte_writeN_of_disjoint _ _ _ _ _ h
theorem read32_congr {m m' : Mem} {a : Nat} (h : ∀ i, i < 4 → m.byte (a + i) = m'.byte (a + i)) :
    m.read32 a = m'.read32 a := by
  simp only [read32, readN_congr h]
theorem EqOn.read32 {P : Nat → Prop} {m m' : Mem} (h : EqOn P m m') (a : Nat) (hp : ∀ i, i < 4 → P (a + i)) :
    m'.read32 a = m.read32 a := by
  simp only [Mem.read32, h.readN a 4 hp]
theorem EqAbove.read32 {s : Nat} {m m' : Mem} (h : EqAbove s m m') {a : Nat} (ha : s ≤ a) :
    m'.read32 a = m.read32 a := EqOn.read32 h a (fun i _ => show s ≤ a + i by omega)
theorem EqAbove.write32 (m : Mem) {s a : Nat} (v : BitVec 32) (h : a + 4 ≤ s) : EqAbove s m (m.write32 a v) :=
  EqAbove.writeN m s a 4 v.toNat h
theorem EqOutside.write32 (m : Mem) {lo hi a : Nat} (v : BitVec 32) (h1 : lo ≤ a) (h2 : a + 4 ≤ hi) :
    EqOutside lo hi m (m.write32 a v) := EqOutside.writeN m lo hi a 4 v.toNat h1 h2

/-! ### 64-bit accesses -/

/-- the 64-bit value at `a` (total; meaningful when `a + 8 ≤ m.size`) -/
def read64 (m : Mem) (a : Nat) : BitVec 64 := BitVec.ofNat 64 (m.readN a 8)
/-- the memory with `v` written at `a` -/
def write64 (m : Mem) (a : Nat) (v : BitVec 64) : Mem := m.writeN a 8 v.toNat

theorem load64_eq_some {m : Mem} {a : Nat} (h : a + 8 ≤ m.size) : m.load64 a = some (m.read64 a) := by
  rw [load64_eq, load64Impl, if_pos h]; rfl
theorem load64_eq_none {m : Mem} {a : Nat} (h : m.size < a + 8) : m.load64 a = none := by
  rw [load64_eq, load64Impl, if_neg (by omega)]
theorem load64_eq_some_iff {m : Mem} {a : Nat} {v : BitVec 64} :
    m.load64 a = some v ↔ a + 8 ≤ m.size ∧ m.read64 a = v := by
  by_cases h : a + 8 ≤ m.size
  · rw [load64_eq_some h]; constructor
    · intro e; exact ⟨h, Option.some.inj e⟩
    · intro e; rw [e.2]
  · rw [load64_eq_none (by omega)]; constructor
    · intro e; cases e
    · intro e; exact absurd e.1 h
theorem store64_eq_some {m : Mem} {a : Nat} {v : BitVec 64} (h : a + 8 ≤ m.size) :
    m.store64 a v = some (m.write64 a v) := by
  rw [store64_eq, store64Impl, if_pos h]; rfl
theorem store64_eq_none {m : Mem} {a : Nat} {v : BitVec 64} (h : m.size < a + 8) : m.store64 a v = none := by
  rw [store64_eq, store64Impl, if_neg (by omega)]
theorem store64_eq_some_iff {m m' : Mem} {a : Nat} {v : BitVec 64} :
    m.store64 a v = some m' ↔ a + 8 ≤ m.size ∧ m' = m.write64 a v := by
  by_cases h : a + 8 ≤ m.size
  · rw [store64_eq_some h]; constructor
    · intro e; exact ⟨h, (Option.some.inj e).symm⟩
    · intro e; rw [e.2]
  · rw [store64_eq_none (by omega)]; constructor
    · intro e; cases e
    · intro e; exact absurd e.1 h

@[simp] theorem size_write64 (m : Mem) (a : Nat) (v : BitVec 64) : (m.write64 a v).size = m.size := size_writeN _ _ _ _
@[simp] theorem maxPages_write64 (m : Mem) (a : Nat) (v : BitVec 64) : (m.write64 a v).maxPages = m.maxPages := maxPages_writeN _ _ _ _
@[simp] theorem pages_write64 (m : Mem) (a : Nat) (v : BitVec 64) : (m.write64 a v).pages = m.pages := pages_writeN _ _ _ _

theorem read64_write64_same {m : Mem} {a : Nat} {v : BitVec 64} (h : a + 8 ≤ m.size) :
    (m.write64 a v).read64 a = v := by
  simp only [read64, write64, readN_writeN_same _ _ _ _ h]
  apply BitVec.eq_of_toNat_eq
  have := v.isLt
  simp only [BitVec.toNat_ofNat]
  omega
theorem byte_write64_of_disjoint {m : Mem} {a j : Nat} {v : BitVec 64} (h : j < a ∨ a + 8 ≤ j) :
    (m.write64 a v).byte j = m.byte j := byte_writeN_of_disjoint _ _ _ _ _ h
theorem read64_congr {m m' : Mem} {a : Nat} (h : ∀ i, i < 8 → m.byte (a + i) = m'.byte (a + i)) :
    m.read64 a = m'.read64 a := by
  simp only [read64, readN_congr h]
theorem EqOn.read64 {P : Nat → Prop} {m m' : Mem} (h : EqOn P m m') (a : Nat) (hp : ∀ i, i < 8 → P (a + i)) :
    m'.read64 a = m.read64 a := by
  simp only [Mem.read64, h.readN a 8 hp]
theorem EqAbove.read64 {s : Nat} {m m' : Mem} (h : EqAbove s m m') {a : Nat} (ha : s ≤ a) :
    m'.read64 a = m.read64 a := EqOn.read64 h a (fun i _ => show s ≤ a + i by omega)
theorem EqAbove.write64 (m : Mem) {s a : Nat} (v : BitVec 64) (h : a + 8 ≤ s) : EqAbove s m (m.write64 a v) :=
  EqAbove.writeN m s a 8 v.toNat h
theorem EqOutside.write64 (m : Mem) {lo hi a : Nat} (v : BitVec 64) (h1 : lo ≤ a) (h2 : a + 8 ≤ hi) :
    EqOutside lo hi m (m.write64 a v) := EqOutside.writeN m lo hi a 8 v.toNat h1 h2

/-- the 128-bit value at `a` (total; meaningful when `a + 16 ≤ m.size`) -/
def read128 (m : Mem) (a : Nat) : BitVec 128 := BitVec.ofNat 128 (m.readN a 16)
/-- the memory with `v` written at `a` -/
def write128 (m : Mem) (a : Nat) (v : BitVec 128) : Mem := m.writeN a 16 v.toNat

theorem load128_eq_some {m : Mem} {a : Nat} (h : a + 16 ≤ m.size) : m.load128 a = some (m.read128 a) := by
  rw [load128_eq, load128Impl, if_pos h]; rfl
theorem load128_eq_none {m : Mem} {a : Nat} (h : m.size < a + 16) : m.load128 a = none := by
  rw [load128_eq, load128Impl, if_neg (by omega)]
theorem load128_eq_some_iff {m : Mem} {a : Nat} {v : BitVec 128} :
    m.load128 a = some v ↔ a + 16 ≤ m.size ∧ m.read128 a = v := by
  by_cases h : a + 16 ≤ m.size
  · rw [load128_eq_some h]; constructor
    · intro e; exact ⟨h, Option.some.inj e⟩
    · intro e; rw [e.2]
  · rw [load128_eq_none (by omega)]; constructor
    · intro e; cases e
    · intro e; exact absurd e.1 h
theorem store128_eq_some {m : Mem} {a : Nat} {v : BitVec 128} (h : a + 16 ≤ m.size) :
    m.store128 a v = some (m.write128 a v) := by
  rw [store128_eq, store128Impl, if_pos h]; rfl
theorem store128_eq_none {m : Mem} {a : Nat} {v : BitVec 128} (h : m.size < a + 16) : m.store128 a v = none := by
  rw [store128_eq, store128Impl, if_neg (by omega)]
theorem store128_eq_some_iff {m m' : Mem} {a : Nat} {v : BitVec 128} :
    m.store128 a v = some m' ↔ a + 16 ≤ m.size ∧ m' = m.write128 a v := by
  by_cases h : a + 16 ≤ m.size
  · rw [store128_eq_some h]; constructor
    · intro e; exact ⟨h, (Option.some.inj e).symm⟩
    · intro e; rw [e.2]
  · rw [store128_eq_none (by omega)]; constructor
    · intro e; cases e
    · intro e; exact absurd e.1 h

@[simp] theorem size_write128 (m : Mem) (a : Nat) (v : BitVec 128) : (m.write128 a v).size = m.size := size_writeN _ _ _ _
@[simp] theorem maxPages_write128 (m : Mem) (a : Nat) (v : BitVec 128) : (m.write128 a v).maxPages = m.maxPages := maxPages_writeN _ _ _ _
@[simp] theorem pages_write128 (m : Mem) (a : Nat) (v : BitVec 128) : (m.write128 a v).pages = m.pages := pages_writeN _ _ _ _

theorem read128_write128_same {m : Mem} {a : Nat} {v : BitVec 128} (h : a + 16 ≤ m.size) :
    (m.write128 a v).read128 a = v := by
  simp only [read128, write128, readN_writeN_same _ _ _ _ h]
  apply BitVec.eq_of_toNat_eq
  have := v.isLt
  simp only [BitVec.toNat_ofNat]
  omega
theorem byte_write128_of_disjoint {m : Mem} {a j : Nat} {v : BitVec 128} (h : j < a ∨ a + 16 ≤ j) :
    (m.write128 a v).byte j = m.byte j := byte_writeN_of_disjoint _ _ _ _ _ h
theorem read128_congr {m m' : Mem} {a : Nat} (h : ∀ i, i < 16 → m.byte (a + i) = m'.byte (a + i)) :
    m.read128 a = m'.read128 a := by
  simp only [read128, readN_congr h]
theorem EqOn.read128 {P : Nat → Prop} {m m' : Mem} (h : EqOn P m m') (a : Nat) (hp : ∀ i, i < 16 → P (a + i)) :
    m'.read128 a = m.read128 a := by
  simp only [Mem.read128, h.readN a 16 hp]
theorem EqAbove.read128 {s : Nat} {m m' : Mem} (h : EqAbove s m m') {a : Nat} (ha : s ≤ a) :
    m'.read128 a = m.read128 a := EqOn.read128 h a (fun i _ => show s ≤ a + i by omega)
theorem EqAbove.write128 (m : Mem) {s a : Nat} (v : BitVec 128) (h : a + 16 ≤ s) : EqAbove s m (m.write128 a v) :=
  EqAbove.writeN m s a 16 v.toNat h
theorem EqOutside.write128 (m : Mem) {lo hi a : Nat} (v : BitVec 128) (h1 : lo ≤ a) (h2 : a + 16 ≤ hi) :
    EqOutside lo hi m (m.write128 a v) := EqOutside.writeN m lo hi a 16 v.toNat h1 h2

/-! ### read over write, every pair of widths -/
theorem read8_write8_disjoint {m : Mem} {a b : Nat} {v : BitVec 8} (h : a + 1 ≤ b ∨ b + 1 ≤ a) :
    (m.write8 b v).read8 a = m.read8 a := by
  simp only [read8, write8, readN_writeN_disjoint _ _ _ _ _ _ h]
theorem write8_write8_comm {m : Mem} {a b : Nat} {v : BitVec 8} {u : BitVec 8} (h : a + 1 ≤ b ∨ b + 1 ≤ a) :
    (m.write8 a v).write8 b u = (m.write8 b u).write8 a v := writeN_comm _ _ _ _ _ _ _ h
theorem read8_write16_disjoint {m : Mem} {a b : Nat} {v : BitVec 16} (h : a + 1 ≤ b ∨ b + 2 ≤ a) :
    (m.write16 b v).read8 a = m.read8 a := by
  simp only [read8, write16, readN_writeN_disjoint _ _ _ _ _ _ h]
theorem write8_write16_comm {m : Mem} {a b : Nat} {v : BitVec 8} {u : BitVec 16} (h : a + 1 ≤ b ∨ b + 2 ≤ a) :
    (m.write8 a v).write16 b u = (m.write16 b u).write8 a v := writeN_comm _ _ _ _ _ _ _ h
theorem read8_write32_disjoint {m : Mem} {a b : Nat} {v : BitVec 32} (h : a + 1 ≤ b ∨ b + 4 ≤ a) :
    (m.write32 b v).read8 a = m.read8 a := by
  simp only [read8, write32, readN_writeN_disjoint _ _ _ _ _ _ h]
theorem write8_write32_comm {m : Mem} {a b : Nat} {v : BitVec 8} {u : BitVec 32} (h : a + 1 ≤ b ∨ b + 4 ≤ a) :
    (m.write8 a v).write32 b u = (m.write32 b u).write8 a v := writeN_comm _ _ _ _ _ _ _ h
theorem read8_write64_disjoint {m : Mem} {a b : Nat} {v : BitVec 64} (h : a + 1 ≤ b ∨ b + 8 ≤ a) :
    (m.write64 b v).read8 a = m.read8 a := by
  simp only [read8, write64, readN_writeN_disjoint _ _ _ _ _ _ h]
theorem write8_write64_comm {m : Mem} {a b : Nat} {v : BitVec 8} {u : BitVec 64} (h : a + 1 ≤ b ∨ b + 8 ≤ a) :
    (m.write8 a v).write64 b u = (m.write64 b u).write8 a v := writeN_comm _ _ _ _ _ _ _ h
theorem read16_write8_disjoint {m : Mem} {a b : Nat} {v : BitVec 8} (h : a + 2 ≤ b ∨ b + 1 ≤ a) :
    (m.write8 b v).read16 a = m.read16 a := by
  simp only [read16, write8, readN_writeN_disjoint _ _ _ _ _ _ h]
theorem write16_write8_comm {m : Mem} {a b : Nat} {v : BitVec 16} {u : BitVec 8} (h : a + 2 ≤ b ∨ b + 1 ≤ a) :
    (m.write16 a v).write8 b u = (m.write8 b u).write16 a v := writeN_comm _ _ _ _ _ _ _ h
theorem read16_write16_disjoint {m : Mem} {a b : Nat} {v : BitVec 16} (h : a + 2 ≤ b ∨ b + 2 ≤ a) :
    (m.write16 b v).read16 a = m.read16 a := by
  simp only [read16, write16, readN_writeN_disjoint _ _ _ _ _ _ h]
theorem write16_write16_comm {m : Mem} {a b : Nat} {v : BitVec 16} {u : BitVec 16} (h : a + 2 ≤ b ∨ b + 2 ≤ a) :
    (m.write16 a v).write16 b u = (m.write16 b u).write16 a v := writeN_comm _ _ _ _ _ _ _ h
theorem read16_write32_disjoint {m : Mem} {a b : Nat} {v : BitVec 32} (h : a + 2 ≤ b ∨ b + 4 ≤ a) :
    (m.write32 b v).read16 a = m.read16 a := by
  simp only [read16, write32, readN_writeN_disjoint _ _ _ _ _ _ h]
theorem write16_write32_comm {m : Mem} {a b : Nat} {v : BitVec 16} {u : BitVec 32} (h : a + 2 ≤ b ∨ b + 4 ≤ a) :
    (m.write16 a v).write32 b u = (m.write32 b u).write16 a v := writeN_comm _ _ _ _ _ _ _ h
theorem read16_write64_disjoint {m : Mem} {a b : Nat} {v : BitVec 64} (h : a + 2 ≤ b ∨ b + 8 ≤ a) :
    (m.write64 b v).read16 a = m.read16 a := by
  simp only [read16, write64, readN_writeN_disjoint _ _ _ _ _ _ h]
theorem write16_write64_comm {m : Mem} {a b : Nat} {v : BitVec 16} {u : BitVec 64} (h : a + 2 ≤ b ∨ b + 8 ≤ a) :
    (m.write16 a v).write64 b u = (m.write64 b u).write16 a v := writeN_comm _ _ _ _ _ _ _ h
theorem read32_write8_disjoint {m : Mem} {a b : Nat} {v : BitVec 8} (h : a + 4 ≤ b ∨ b + 1 ≤ a) :
    (m.write8 b v).read32 a = m.read32 a := by
  simp only [read32, write8, readN_writeN_disjoint _ _ _ _ _ _ h]
theorem write32_write8_comm {m : Mem} {a b : Nat} {v : BitVec 32} {u : BitVec 8} (h : a + 4 ≤ b ∨ b + 1 ≤ a) :
    (m.write32 a v).write8 b u = (m.write8 b u).write32 a v := writeN_comm _ _ _ _ _ _ _ h
theorem read32_write16_disjoint {m : Mem} {a b : Nat} {v : BitVec 16} (h : a + 4 ≤ b ∨ b + 2 ≤ a) :
    (m.write16 b v).read32 a = m.read32 a := by
  simp only [read32, write16, readN_writeN_disjoint _ _ _ _ _ _ h]
theorem write32_write16_comm {m : Mem} {a b : Nat} {v : BitVec 32} {u : BitVec 16} (h : a + 4 ≤ b ∨ b + 2 ≤ a) :
    (m.write32 a v).write16 b u = (m.write16 b u).write32 a v := writeN_comm _ _ _ _ _ _ _ h
theorem read32_write32_disjoint {m : Mem} {a b : Nat} {v : BitVec 32} (h : a + 4 ≤ b ∨ b + 4 ≤ a) :
    (m.write32 b v).read32 a = m.read32 a := by
  simp only [read32, write32, readN_writeN_disjoint _ _ _ _ _ _ h]
theorem write32_write32_comm {m : Mem} {a b : Nat} {v : BitVec 32} {u : BitVec 32} (h : a + 4 ≤ b ∨ b + 4 ≤ a) :
    (m.write32 a v).write32 b u = (m.write32 b u).write32 a v := writeN_comm _ _ _ _ _ _ _ h
theorem read32_write64_disjoint {m : Mem} {a b : Nat} {v : BitVec 64} (h : a + 4 ≤ b ∨ b + 8 ≤ a) :
    (m.write64 b v).read32 a = m.read32 a := by
  simp only [read32, write64, readN_writeN_disjoint _ _ _ _ _ _ h]
theorem write32_write64_comm {m : Mem} {a b : Nat} {v : BitVec 32} {u : BitVec 64} (h : a + 4 ≤ b ∨ b + 8 ≤ a) :
    (m.write32 a v).write64 b u = (m.write64 b u).write32 a v := writeN_comm _ _ _ _ _ _ _ h
theorem read64_write8_disjoint {m : Mem} {a b : Nat} {v : BitVec 8} (h : a + 8 ≤ b ∨ b + 1 ≤ a) :
    (m.write8 b v).read64 a = m.read64 a := by
  simp only [read64, write8, readN_writeN_disjoint _ _ _ _ _ _ h]
theorem write64_write8_comm {m : Mem} {a b : Nat} {v : BitVec 64} {u : BitVec 8} (h : a + 8 ≤ b ∨ b + 1 ≤ a) :
    (m.write64 a v).write8 b u = (m.write8 b u).write64 a v := writeN_comm _ _ _ _ _ _ _ h
theorem read64_write16_disjoint {m : Mem} {a b : Nat} {v : BitVec 16} (h : a + 8 ≤ b ∨ b + 2 ≤ a) :
    (m.write16 b v).read64 a = m.read64 a := by
  simp only [read64, write16, readN_writeN_disjoint _ _ _ _ _ _ h]
theorem write64_write16_comm {m : Mem} {a b : Nat} {v : BitVec 64} {u : BitVec 16} (h : a + 8 ≤ b ∨ b + 2 ≤ a) :
    (m.write64 a v).write16 b u = (m.write16 b u).write64 a v := writeN_comm _ _ _ _ _ _ _ h
theorem read64_write32_disjoint {m : Mem} {a b : Nat} {v : BitVec 32} (h : a + 8 ≤ b ∨ b + 4 ≤ a) :
    (m.write32 b v).read64 a = m.read64 a := by
  simp only [read64, write32, readN_writeN_disjoint _ _ _ _ _ _ h]
theorem write64_write32_comm {m : Mem} {a b : Nat} {v : BitVec 64} {u : BitVec 32} (h : a + 8 ≤ b ∨ b + 4 ≤ a) :
    (m.write64 a v).write32 b u = (m.write32 b u).write64 a v := writeN_comm _ _ _ _ _ _ _ h
theorem read64_write64_disjoint {m : Mem} {a b : Nat} {v : BitVec 64} (h : a + 8 ≤ b ∨ b + 8 ≤ a) :
    (m.write64 b v).read64 a = m.read64 a := by
  simp only [read64, write64, readN_writeN_disjoint _ _ _ _ _ _ h]
theorem write64_write64_comm {m : Mem} {a b : Nat} {v : BitVec 64} {u : BitVec 64} (h : a + 8 ≤ b ∨ b + 8 ≤ a) :
    (m.write64 a v).write64 b u = (m.write64 b u).write64 a v := writeN_comm _ _ _ _ _ _ _ h

theorem read8_write128_disjoint {m : Mem} {a b : Nat} {v : BitVec 128} (h : a + 1 ≤ b ∨ b + 16 ≤ a) :
    (m.write128 b v).read8 a = m.read8 a := by
  simp only [read8, write128, readN_writeN_disjoint _ _ _ _ _ _ h]
theorem write8_write128_comm {m : Mem} {a b : Nat} {v : BitVec 8} {u : BitVec 128} (h : a + 1 ≤ b ∨ b + 16 ≤ a) :
    (m.write8 a v).write128 b u = (m.write128 b u).write8 a v := writeN_comm _ _ _ _ _ _ _ h
theorem read16_write128_disjoint {m : Mem} {a b : Nat} {v : BitVec 128} (h : a + 2 ≤ b ∨ b + 16 ≤ a) :
    (m.write128 b v).read16 a = m.read16 a := by
  simp only [read16, write128, readN_writeN_disjoint _ _ _ _ _ _ h]
theorem write16_write128_comm {m : Mem} {a b : Nat} {v : BitVec 16} {u : BitVec 128} (h : a + 2 ≤ b ∨ b + 16 ≤ a) :
    (m.write16 a v).write128 b u = (m.write128 b u).write16 a v := writeN_comm _ _ _ _ _ _ _ h
theorem read32_write128_disjoint {m : Mem} {a b : Nat} {v : BitVec 128} (h : a + 4 ≤ b ∨ b + 16 ≤ a) :
    (m.write128 b v).read32 a = m.read32 a := by
  simp only [read32, write128, readN_writeN_disjoint _ _ _ _ _ _ h]
theorem write32_write128_comm {m : Mem} {a b : Nat} {v : BitVec 32} {u : BitVec 128} (h : a + 4 ≤ b ∨ b + 16 ≤ a) :
    (m.write32 a v).write128 b u = (m.write128 b u).write32 a v := writeN_comm _ _ _ _ _ _ _ h
theorem read64_write128_disjoint {m : Mem} {a b : Nat} {v : BitVec 128} (h : a + 8 ≤ b ∨ b + 16 ≤ a) :
    (m.write128 b v).read64 a = m.read64 a := by
  simp only [read64, write128, readN_writeN_disjoint _ _ _ _ _ _ h]
theorem write64_write128_comm {m : Mem} {a b : Nat} {v : BitVec 64} {u : BitVec 128} (h : a + 8 ≤ b ∨ b + 16 ≤ a) :
    (m.write64 a v).write128 b u = (m.write128 b u).write64 a v := writeN_comm _ _ _ _ _ _ _ h
theorem read128_write8_disjoint {m : Mem} {a b : Nat} {v : BitVec 8} (h : a + 16 ≤ b ∨ b + 1 ≤ a) :
    (m.write8 b v).read128 a = m.read128 a := by
  simp only [read128, write8, readN_writeN_disjoint _ _ _ _ _ _ h]
theorem write128_write8_comm {m : Mem} {a b : Nat} {v : BitVec 128} {u : BitVec 8} (h : a + 16 ≤ b ∨ b + 1 ≤ a) :
    (m.write128 a v).write8 b u = (m.write8 b u).write128 a v := writeN_comm _ _ _ _ _ _ _ h
theorem read128_write16_disjoint {m : Mem} {a b : Nat} {v : BitVec 16} (h : a + 16 ≤ b ∨ b + 2 ≤ a) :
    (m.write16 b v).read128 a = m.read128 a := by
  simp only [read128, write16, readN_writeN_disjoint _ _ _ _ _ _ h]
theorem write128_write16_comm {m : Mem} {a b : Nat} {v : BitVec 128} {u : BitVec 16} (h : a + 16 ≤ b ∨ b + 2 ≤ a) :
    (m.write128 a v).write16 b u = (m.write16 b u).write128 a v := writeN_comm _ _ _ _ _ _ _ h
theorem read128_write32_disjoint {m : Mem} {a b : Nat} {v : BitVec 32} (h : a + 16 ≤ b ∨ b + 4 ≤ a) :
    (m.write32 b v).read128 a = m.read128 a := by
  simp only [read128, write32, readN_writeN_disjoint _ _ _ _ _ _ h]
theorem write128_write32_comm {m : Mem} {a b : Nat} {v : BitVec 128} {u : BitVec 32} (h : a + 16 ≤ b ∨ b + 4 ≤ a) :
    (m.write128 a v).write32 b u = (m.write32 b u).write128 a v := writeN_comm _ _ _ _ _ _ _ h
theorem read128_write64_disjoint {m : Mem} {a b : Nat} {v : BitVec 64} (h : a + 16 ≤ b ∨ b + 8 ≤ a) :
    (m.write64 b v).read128 a = m.read128 a := by
  simp only [read128, write64, readN_writeN_disjoint _ _ _ _ _ _ h]
theorem write128_write64_comm {m : Mem} {a b : Nat} {v : BitVec 128} {u : BitVec 64} (h : a + 16 ≤ b ∨ b + 8 ≤ a) :
    (m.write128 a v).write64 b u = (m.write64 b u).write128 a v := writeN_comm _ _ _ _ _ _ _ h
theorem read128_write128_disjoint {m : Mem} {a b : Nat} {v : BitVec 128} (h : a + 16 ≤ b ∨ b + 16 ≤ a) :
    (m.write128 b v).read128 a = m.read128 a := by
  simp only [read128, write128, readN_writeN_disjoint _ _ _ _ _ _ h]
theorem write128_write128_comm {m : Mem} {a b : Nat} {v : BitVec 128} {u : BitVec 128} (h : a + 16 ≤ b ∨ b + 16 ≤ a) :
    (m.write128 a v).write128 b u = (m.write128 b u).write128 a v := writeN_comm _ _ _ _ _ _ _ h

/-! ### typed views: arrays -/

/-- `n` consecutive 8-bit values starting at `a` -/
def u8s (m : Mem) (a n : Nat) : List (BitVec 8) := (List.range n).map (fun i => m.read8 (a + i))
@[simp] theorem length_u8s (m : Mem) (a n : Nat) : (m.u8s a n).length = n := by simp [u8s]
theorem getElem_u8s (m : Mem) (a n i : Nat) (h : i < n) :
    (m.u8s a n)[i]'(by simpa using h) = m.read8 (a + i) := by simp [u8s]
theorem getElem?_u8s (m : Mem) (a n i : Nat) (h : i < n) : (m.u8s a n)[i]? = some (m.read8 (a + i)) := by
  simp [u8s, h]
theorem u8s_zero (m : Mem) (a : Nat) : m.u8s a 0 = [] := rfl
theorem u8s_succ (m : Mem) (a n : Nat) : m.u8s a (n + 1) = m.u8s a n ++ [m.read8 (a + n)] := by
  simp [u8s, List.range_succ]
theorem EqOn.u8s {P : Nat → Prop} {m m' : Mem} (h : EqOn P m m') (a n : Nat) (hp : ∀ j, a ≤ j → j < a + n → P j) :
    m'.u8s a n = m.u8s a n := by
  simp only [Mem.u8s]
  apply List.map_congr_left
  intro i hi
  have hi' : i < n := List.mem_range.mp hi
  exact EqOn.read8 h _ (fun k hk => hp _ (by omega) (by omega))
theorem u8s_write8_disjoint {m : Mem} {a n b : Nat} {v : BitVec 8} (h : a + n ≤ b ∨ b + 1 ≤ a) :
    (m.write8 b v).u8s a n = m.u8s a n := by
  simp only [u8s]
  apply List.map_congr_left
  intro i hi
  have hi' : i < n := List.mem_range.mp hi
  exact read8_write8_disjoint (by omega)
theorem u8s_write16_disjoint {m : Mem} {a n b : Nat} {v : BitVec 16} (h : a + n ≤ b ∨ b + 2 ≤ a) :
    (m.write16 b v).u8s a n = m.u8s a n := by
  simp only [u8s]
  apply List.map_congr_left
  intro i hi
  have hi' : i < n := List.mem_range.mp hi
  exact read8_write16_disjoint (by omega)
theorem u8s_write32_disjoint {m : Mem} {a n b : Nat} {v : BitVec 32} (h : a + n ≤ b ∨ b + 4 ≤ a) :
    (m.write32 b v).u8s a n = m.u8s a n := by
  simp only [u8s]
  apply List.map_congr_left
  intro i hi
  have hi' : i < n := List.mem_range.mp hi
  exact read8_write32_disjoint (by omega)
theorem u8s_write64_disjoint {m : Mem} {a n b : Nat} {v : BitVec 64} (h : a + n ≤ b ∨ b + 8 ≤ a) :
    (m.write64 b v).u8s a n = m.u8s a n := by
  simp only [u8s]
  apply List.map_congr_left
  intro i hi
  have hi' : i < n := List.mem_range.mp hi
  exact read8_write64_disjoint (by omega)
/-- writing element `i` of an array updates the view at `i` -/
theorem u8s_write8_at {m : Mem} {a n i : Nat} {v : BitVec 8} (hi : i < n) (hb : a + n ≤ m.size) :
    (m.write8 (a + i) v).u8s a n = (m.u8s a n).set i v := by
  apply List.ext_getElem (by simp)
  intro j h1 h2
  have hj : j < n := by simpa using h1
  rw [getElem_u8s _ _ _ _ hj, List.getElem_set]
  by_cases e : i = j
  · subst e
    rw [if_pos rfl]
    exact read8_write8_same (by omega)
  · rw [if_neg e, getElem_u8s _ _ _ _ hj]
    exact read8_write8_disjoint (by omega)

/-- `n` consecutive 16-bit values starting at `a` -/
def u16s (m : Mem) (a n : Nat) : List (BitVec 16) := (List.range n).map (fun i => m.read16 (a + 2 * i))
@[simp] theorem length_u16s (m : Mem) (a n : Nat) : (m.u16s a n).length = n := by simp [u16s]
theorem getElem_u16s (m : Mem) (a n i : Nat) (h : i < n) :
    (m.u16s a n)[i]'(by simpa using h) = m.read16 (a + 2 * i) := by simp [u16s]
theorem getElem?_u16s (m : Mem) (a n i : Nat) (h : i < n) : (m.u16s a n)[i]? = some (m.read16 (a + 2 * i)) := by
  simp [u16s, h]
theorem u16s_zero (m : Mem) (a : Nat) : m.u16s a 0 = [] := rfl
theorem u16s_succ (m : Mem) (a n : Nat) : m.u16s a (n + 1) = m.u16s a n ++ [m.read16 (a + 2 * n)] := by
  simp [u16s, List.range_succ]
theorem EqOn.u16s {P : Nat → Prop} {m m' : Mem} (h : EqOn P m m') (a n : Nat) (hp : ∀ j, a ≤ j → j < a + 2 * n → P j) :
    m'.u16s a n = m.u16s a n := by
  simp only [Mem.u16s]
  apply List.map_congr_left
  intro i hi
  have hi' : i < n := List.mem_range.mp hi
  exact EqOn.read16 h _ (fun k hk => hp _ (by omega) (by omega))
theorem u16s_write8_disjoint {m : Mem} {a n b : Nat} {v : BitVec 8} (h : a + 2 * n ≤ b ∨ b + 1 ≤ a) :
    (m.write8 b v).u16s a n = m.u16s a n := by
  simp only [u16s]
  apply List.map_congr_left
  intro i hi
  have hi' : i < n := List.mem_range.mp hi
  exact read16_write8_disjoint (by omega)
theorem u16s_write16_disjoint {m : Mem} {a n b : Nat} {v : BitVec 16} (h : a + 2 * n ≤ b ∨ b + 2 ≤ a) :
    (m.write16 b v).u16s a n = m.u16s a n := by
  simp only [u16s]
  apply List.map_congr_left
  intro i hi
  have hi' : i < n := List.mem_range.mp hi
  exact read16_write16_disjoint (by omega)
theorem u16s_write32_disjoint {m : Mem} {a n b : Nat} {v : BitVec 32} (h : a + 2 * n ≤ b ∨ b + 4 ≤ a) :
    (m.write32 b v).u16s a n = m.u16s a n := by
  simp only [u16s]
  apply List.map_congr_left
  intro i hi
  have hi' : i < n := List.mem_range.mp hi
  exact read16_write32_disjoint (by omega)
theorem u16s_write64_disjoint {m : Mem} {a n b : Nat} {v : BitVec 64} (h : a + 2 * n ≤ b ∨ b + 8 ≤ a) :
    (m.write64 b v).u16s a n = m.u16s a n := by
  simp only [u16s]
  apply List.map_congr_left
  intro i hi
  have hi' : i < n := List.mem_range.mp hi
  exact read16_write64_disjoint (by omega)
/-- writing element `i` of an array updates the view at `i` -/
theorem u16s_write16_at {m : Mem} {a n i : Nat} {v : BitVec 16} (hi : i < n) (hb : a + 2 * n ≤ m.size) :
    (m.write16 (a + 2 * i) v).u16s a n = (m.u16s a n).set i v := by
  apply List.ext_getElem (by simp)
  intro j h1 h2
  have hj : j < n := by simpa using h1
  rw [getElem_u16s _ _ _ _ hj, List.getElem_set]
  by_cases e : i = j
  · subst e
    rw [if_pos rfl]
    exact read16_write16_same (by omega)
  · rw [if_neg e, getElem_u16s _ _ _ _ hj]
    exact read16_write16_disjoint (by omega)

/-- `n` consecutive 32-bit values starting at `a` -/
def u32s (m : Mem) (a n : Nat) : List (BitVec 32) := (List.range n).map (fun i => m.read32 (a + 4 * i))
@[simp] theorem length_u32s (m : Mem) (a n : Nat) : (m.u32s a n).length = n := by simp [u32s]
theorem getElem_u32s (m : Mem) (a n i : Nat) (h : i < n) :
    (m.u32s a n)[i]'(by simpa using h) = m.read32 (a + 4 * i) := by simp [u32s]
theorem getElem?_u32s (m : Mem) (a n i : Nat) (h : i < n) : (m.u32s a n)[i]? = some (m.read32 (a + 4 * i)) := by
  simp [u32s, h]
theorem u32s_zero (m : Mem) (a : Nat) : m.u32s a 0 = [] := rfl
theorem u32s_succ (m : Mem) (a n : Nat) : m.u32s a (n + 1) = m.u32s a n ++ [m.read32 (a + 4 * n)] := by
  simp [u32s, List.range_succ]
theorem EqOn.u32s {P : Nat → Prop} {m m' : Mem} (h : EqOn P m m') (a n : Nat) (hp : ∀ j, a ≤ j → j < a + 4 * n → P j) :
    m'.u32s a n = m.u32s a n := by
  simp only [Mem.u32s]
  apply List.map_congr_left
  intro i hi
  have hi' : i < n := List.mem_range.mp hi
  exact EqOn.read32 h _ (fun k hk => hp _ (by omega) (by omega))
theorem u32s_write8_disjoint {m : Mem} {a n b : Nat} {v : BitVec 8} (h : a + 4 * n ≤ b ∨ b + 1 ≤ a) :
    (m.write8 b v).u32s a n = m.u32s a n := by
  simp only [u32s]
  apply List.map_congr_left
  intro i hi
  have hi' : i < n := List.mem_range.mp hi
  exact read32_write8_disjoint (by omega)
theorem u32s_write16_disjoint {m : Mem} {a n b : Nat} {v : BitVec 16} (h : a + 4 * n ≤ b ∨ b + 2 ≤ a) :
    (m.write16 b v).u32s a n = m.u32s a n := by
  simp only [u32s]
  apply List.map_congr_left
  intro i hi
  have hi' : i < n := List.mem_range.mp hi
  exact read32_write16_disjoint (by omega)
theorem u32s_write32_disjoint {m : Mem} {a n b : Nat} {v : BitVec 32} (h : a + 4 * n ≤ b ∨ b + 4 ≤ a) :
    (m.write32 b v).u32s a n = m.u32s a n := by
  simp only [u32s]
  apply List.map_congr_left
  intro i hi
  have hi' : i < n := List.mem_range.mp hi
  exact read32_write32_disjoint (by omega)
theorem u32s_write64_disjoint {m : Mem} {a n b : Nat} {v : BitVec 64} (h : a + 4 * n ≤ b ∨ b + 8 ≤ a) :
    (m.write64 b v).u32s a n = m.u32s a n := by
  simp only [u32s]
  apply List.map_congr_left
  intro i hi
  have hi' : i < n := List.mem_range.mp hi
  exact read32_write64_disjoint (by omega)
/-- writing element `i` of an array updates the view at `i` -/
theorem u32s_write32_at {m : Mem} {a n i : Nat} {v : BitVec 32} (hi : i < n) (hb : a + 4 * n ≤ m.size) :
    (m.write32 (a + 4 * i) v).u32s a n = (m.u32s a n).set i v := by
  apply List.ext_getElem (by simp)
  intro j h1 h2
  have hj : j < n := by simpa using h1
  rw [getElem_u32s _ _ _ _ hj, List.getElem_set]
  by_cases e : i = j
  · subst e
    rw [if_pos rfl]
    exact read32_write32_same (by omega)
  · rw [if_neg e, getElem_u32s _ _ _ _ hj]
    exact read32_write32_disjoint (by omega)

/-- `n` consecutive 64-bit values starting at `a` -/
def u64s (m : Mem) (a n : Nat) : List (BitVec 64) := (List.range n).map (fun i => m.read64 (a + 8 * i))
@[simp] theorem length_u64s (m : Mem) (a n : Nat) : (m.u64s a n).length = n := by simp [u64s]
theorem getElem_u64s (m : Mem) (a n i : Nat) (h : i < n) :
    (m.u64s a n)[i]'(by simpa using h) = m.read64 (a + 8 * i) := by simp [u64s]
theorem getElem?_u64s (m : Mem) (a n i : Nat) (h : i < n) : (m.u64s a n)[i]? = some (m.read64 (a + 8 * i)) := by
  simp [u64s, h]
theorem u64s_zero (m : Mem) (a : Nat) : m.u64s a 0 = [] := rfl
theorem u64s_succ (m : Mem) (a n : Nat) : m.u64s a (n + 1) = m.u64s a n ++ [m.read64 (a + 8 * n)] := by
  simp [u64s, List.range_succ]
theorem EqOn.u64s {P : Nat → Prop} {m m' : Mem} (h : EqOn P m m') (a n : Nat) (hp : ∀ j, a ≤ j → j < a + 8 * n → P j) :
    m'.u64s a n = m.u64s a n := by
  simp only [Mem.u64s]
  apply List.map_congr_left
  intro i hi
  have hi' : i < n := List.mem_range.mp hi
  exact EqOn.read64 h _ (fun k hk => hp _ (by omega) (by omega))
theorem u64s_write8_disjoint {m : Mem} {a n b : Nat} {v : BitVec 8} (h : a + 8 * n ≤ b ∨ b + 1 ≤ a) :
    (m.write8 b v).u64s a n = m.u64s a n := by
  simp only [u64s]
  apply List.map_congr_left
  intro i hi
  have hi' : i < n := List.mem_range.mp hi
  exact read64_write8_disjoint (by omega)
theorem u64s_write16_disjoint {m : Mem} {a n b : Nat} {v : BitVec 16} (h : a + 8 * n ≤ b ∨ b + 2 ≤ a) :
    (m.write16 b v).u64s a n = m.u64s a n := by
  simp only [u64s]
  apply List.map_congr_left
  intro i hi
  have hi' : i < n := List.mem_range.mp hi
  exact read64_write16_disjoint (by omega)
theorem u64s_write32_disjoint {m : Mem} {a n b : Nat} {v : BitVec 32} (h : a + 8 * n ≤ b ∨ b + 4 ≤ a) :
    (m.write32 b v).u64s a n = m.u64s a n := by
  simp only [u64s]
  apply List.map_congr_left
  intro i hi
  have hi' : i < n := List.mem_range.mp hi
  exact read64_write32_disjoint (by omega)
theorem u64s_write64_disjoint {m : Mem} {a n b : Nat} {v : BitVec 64} (h : a + 8 * n ≤ b ∨ b + 8 ≤ a) :
    (m.write64 b v).u64s a n = m.u64s a n := by
  simp only [u64s]
  apply List.map_congr_left
  intro i hi
  have hi' : i < n := List.mem_range.mp hi
  exact read64_write64_disjoint (by omega)
/-- writing element `i` of an array updates the view at `i` -/
theorem u64s_write64_at {m : Mem} {a n i : Nat} {v : BitVec 64} (hi : i < n) (hb : a + 8 * n ≤ m.size) :
    (m.write64 (a + 8 * i) v).u64s a n = (m.u64s a n).set i v := by
  apply List.ext_getElem (by simp)
  intro j h1 h2
  have hj : j < n := by simpa using h1
  rw [getElem_u64s _ _ _ _ hj, List.getElem_set]
  by_cases e : i = j
  · subst e
    rw [if_pos rfl]
    exact read64_write64_same (by omega)
  · rw [if_neg e, getElem_u64s _ _ _ _ hj]
    exact read64_write64_disjoint (by omega)

end Mem
end Wasm2Lean
