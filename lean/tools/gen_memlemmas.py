W = [(8, 1), (16, 2), (32, 4), (64, 8)]
out = []
A = out.append
A('''/-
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
''')

for w, n in W:
    A('''
/-! ### %(w)d-bit accesses -/

/-- the %(w)d-bit value at `a` (total; meaningful when `a + %(n)d ≤ m.size`) -/
def read%(w)d (m : Mem) (a : Nat) : BitVec %(w)d := BitVec.ofNat %(w)d (m.readN a %(n)d)
/-- the memory with `v` written at `a` -/
def write%(w)d (m : Mem) (a : Nat) (v : BitVec %(w)d) : Mem := m.writeN a %(n)d v.toNat

theorem load%(w)d_eq_some {m : Mem} {a : Nat} (h : a + %(n)d ≤ m.size) : m.load%(w)d a = some (m.read%(w)d a) := by
  rw [load%(w)d_eq, load%(w)dImpl, if_pos h]; rfl
theorem load%(w)d_eq_none {m : Mem} {a : Nat} (h : m.size < a + %(n)d) : m.load%(w)d a = none := by
  rw [load%(w)d_eq, load%(w)dImpl, if_neg (by omega)]
theorem load%(w)d_eq_some_iff {m : Mem} {a : Nat} {v : BitVec %(w)d} :
    m.load%(w)d a = some v ↔ a + %(n)d ≤ m.size ∧ m.read%(w)d a = v := by
  by_cases h : a + %(n)d ≤ m.size
  · rw [load%(w)d_eq_some h]; constructor
    · intro e; exact ⟨h, Option.some.inj e⟩
    · intro e; rw [e.2]
  · rw [load%(w)d_eq_none (by omega)]; constructor
    · intro e; cases e
    · intro e; exact absurd e.1 h
theorem store%(w)d_eq_some {m : Mem} {a : Nat} {v : BitVec %(w)d} (h : a + %(n)d ≤ m.size) :
    m.store%(w)d a v = some (m.write%(w)d a v) := by
  rw [store%(w)d_eq, store%(w)dImpl, if_pos h]; rfl
theorem store%(w)d_eq_none {m : Mem} {a : Nat} {v : BitVec %(w)d} (h : m.size < a + %(n)d) : m.store%(w)d a v = none := by
  rw [store%(w)d_eq, store%(w)dImpl, if_neg (by omega)]
theorem store%(w)d_eq_some_iff {m m' : Mem} {a : Nat} {v : BitVec %(w)d} :
    m.store%(w)d a v = some m' ↔ a + %(n)d ≤ m.size ∧ m' = m.write%(w)d a v := by
  by_cases h : a + %(n)d ≤ m.size
  · rw [store%(w)d_eq_some h]; constructor
    · intro e; exact ⟨h, (Option.some.inj e).symm⟩
    · intro e; rw [e.2]
  · rw [store%(w)d_eq_none (by omega)]; constructor
    · intro e; cases e
    · intro e; exact absurd e.1 h

@[simp] theorem size_write%(w)d (m : Mem) (a : Nat) (v : BitVec %(w)d) : (m.write%(w)d a v).size = m.size := size_writeN _ _ _ _
@[simp] theorem maxPages_write%(w)d (m : Mem) (a : Nat) (v : BitVec %(w)d) : (m.write%(w)d a v).maxPages = m.maxPages := maxPages_writeN _ _ _ _
@[simp] theorem pages_write%(w)d (m : Mem) (a : Nat) (v : BitVec %(w)d) : (m.write%(w)d a v).pages = m.pages := pages_writeN _ _ _ _

theorem read%(w)d_write%(w)d_same {m : Mem} {a : Nat} {v : BitVec %(w)d} (h : a + %(n)d ≤ m.size) :
    (m.write%(w)d a v).read%(w)d a = v := by
  simp only [read%(w)d, write%(w)d, readN_writeN_same _ _ _ _ h]
  apply BitVec.eq_of_toNat_eq
  have := v.isLt
  simp only [BitVec.toNat_ofNat]
  omega
theorem byte_write%(w)d_of_disjoint {m : Mem} {a j : Nat} {v : BitVec %(w)d} (h : j < a ∨ a + %(n)d ≤ j) :
    (m.write%(w)d a v).byte j = m.byte j := byte_writeN_of_disjoint _ _ _ _ _ h
theorem read%(w)d_congr {m m' : Mem} {a : Nat} (h : ∀ i, i < %(n)d → m.byte (a + i) = m'.byte (a + i)) :
    m.read%(w)d a = m'.read%(w)d a := by
  simp only [read%(w)d, readN_congr h]
theorem EqOn.read%(w)d {P : Nat → Prop} {m m' : Mem} (h : EqOn P m m') (a : Nat) (hp : ∀ i, i < %(n)d → P (a + i)) :
    m'.read%(w)d a = m.read%(w)d a := by
  simp only [Mem.read%(w)d, h.readN a %(n)d hp]
theorem EqAbove.read%(w)d {s : Nat} {m m' : Mem} (h : EqAbove s m m') {a : Nat} (ha : s ≤ a) :
    m'.read%(w)d a = m.read%(w)d a := EqOn.read%(w)d h a (fun i _ => show s ≤ a + i by omega)
theorem EqAbove.write%(w)d (m : Mem) {s a : Nat} (v : BitVec %(w)d) (h : a + %(n)d ≤ s) : EqAbove s m (m.write%(w)d a v) :=
  EqAbove.writeN m s a %(n)d v.toNat h
theorem EqOutside.write%(w)d (m : Mem) {lo hi a : Nat} (v : BitVec %(w)d) (h1 : lo ≤ a) (h2 : a + %(n)d ≤ hi) :
    EqOutside lo hi m (m.write%(w)d a v) := EqOutside.writeN m lo hi a %(n)d v.toNat h1 h2
''' % dict(w=w, n=n))

A('\n/-! ### read over write, every pair of widths -/\n')
for w, n in W:
    for w2, n2 in W:
        A('''theorem read%(w)d_write%(w2)d_disjoint {m : Mem} {a b : Nat} {v : BitVec %(w2)d} (h : a + %(n)d ≤ b ∨ b + %(n2)d ≤ a) :
    (m.write%(w2)d b v).read%(w)d a = m.read%(w)d a := by
  simp only [read%(w)d, write%(w2)d, readN_writeN_disjoint _ _ _ _ _ _ h]
theorem write%(w)d_write%(w2)d_comm {m : Mem} {a b : Nat} {v : BitVec %(w)d} {u : BitVec %(w2)d} (h : a + %(n)d ≤ b ∨ b + %(n2)d ≤ a) :
    (m.write%(w)d a v).write%(w2)d b u = (m.write%(w2)d b u).write%(w)d a v := writeN_comm _ _ _ _ _ _ _ h
''' % dict(w=w, n=n, w2=w2, n2=n2))

A('\n/-! ### typed views: arrays -/\n')
for w, n in W:
    idx = 'a + i' if n == 1 else 'a + %d * i' % n
    ext = 'a + n' if n == 1 else 'a + %d * n' % n
    A('''
/-- `n` consecutive %(w)d-bit values starting at `a` -/
def u%(w)ds (m : Mem) (a n : Nat) : List (BitVec %(w)d) := (List.range n).map (fun i => m.read%(w)d (%(idx)s))
@[simp] theorem length_u%(w)ds (m : Mem) (a n : Nat) : (m.u%(w)ds a n).length = n := by simp [u%(w)ds]
theorem getElem_u%(w)ds (m : Mem) (a n i : Nat) (h : i < n) :
    (m.u%(w)ds a n)[i]'(by simpa using h) = m.read%(w)d (%(idx)s) := by simp [u%(w)ds]
theorem getElem?_u%(w)ds (m : Mem) (a n i : Nat) (h : i < n) : (m.u%(w)ds a n)[i]? = some (m.read%(w)d (%(idx)s)) := by
  simp [u%(w)ds, h]
theorem u%(w)ds_zero (m : Mem) (a : Nat) : m.u%(w)ds a 0 = [] := rfl
theorem u%(w)ds_succ (m : Mem) (a n : Nat) : m.u%(w)ds a (n + 1) = m.u%(w)ds a n ++ [m.read%(w)d (%(ext)s)] := by
  simp [u%(w)ds, List.range_succ]
theorem EqOn.u%(w)ds {P : Nat → Prop} {m m' : Mem} (h : EqOn P m m') (a n : Nat) (hp : ∀ j, a ≤ j → j < %(ext)s → P j) :
    m'.u%(w)ds a n = m.u%(w)ds a n := by
  simp only [Mem.u%(w)ds]
  apply List.map_congr_left
  intro i hi
  have hi' : i < n := List.mem_range.mp hi
  exact EqOn.read%(w)d h _ (fun k hk => hp _ (by omega) (by omega))
''' % dict(w=w, n=n, idx=idx, ext=ext))
    for w2, n2 in W:
        A('''theorem u%(w)ds_write%(w2)d_disjoint {m : Mem} {a n b : Nat} {v : BitVec %(w2)d} (h : %(ext)s ≤ b ∨ b + %(n2)d ≤ a) :
    (m.write%(w2)d b v).u%(w)ds a n = m.u%(w)ds a n := by
  simp only [u%(w)ds]
  apply List.map_congr_left
  intro i hi
  have hi' : i < n := List.mem_range.mp hi
  exact read%(w)d_write%(w2)d_disjoint (by omega)
''' % dict(w=w, n=n, w2=w2, n2=n2, ext=ext))
    A('''/-- writing element `i` of an array updates the view at `i` -/
theorem u%(w)ds_write%(w)d_at {m : Mem} {a n i : Nat} {v : BitVec %(w)d} (hi : i < n) (hb : %(ext)s ≤ m.size) :
    (m.write%(w)d (%(idx)s) v).u%(w)ds a n = (m.u%(w)ds a n).set i v := by
  apply List.ext_getElem (by simp)
  intro j h1 h2
  have hj : j < n := by simpa using h1
  rw [getElem_u%(w)ds _ _ _ _ hj, List.getElem_set]
  by_cases e : i = j
  · subst e
    rw [if_pos rfl]
    exact read%(w)d_write%(w)d_same (by omega)
  · rw [if_neg e, getElem_u%(w)ds _ _ _ _ hj]
    exact read%(w)d_write%(w)d_disjoint (by omega)
''' % dict(w=w, n=n, idx=idx, ext=ext))

A('''
end Mem
end Wasm2Lean
''')
import sys
open(sys.argv[1], 'w').write(''.join(out))
