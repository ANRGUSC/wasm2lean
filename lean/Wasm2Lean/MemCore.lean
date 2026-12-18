/-
  Wasm2Lean.MemCore — the byte-level facts behind the memory lemma library.

  Nothing here is trusted: these are theorems about the definitions of
  `Wasm2Lean.Memory`.  The library a user works with is `Wasm2Lean.MemLemmas`.
-/
import Wasm2Lean.Memory
set_option linter.deprecated false
namespace Wasm2Lean
namespace Mem

/-! ### byte arrays -/

theorem ba_get! (b : ByteArray) (i : Nat) : b.get! i = (b.data[i]?).getD 0 := by
  cases b with | mk d => simp only [ByteArray.get!, getElem!_def]; cases d[i]? <;> rfl

theorem ba_size_set! (b : ByteArray) (i : Nat) (v : UInt8) : (b.set! i v).size = b.size := by
  cases b with | mk d => simp [ByteArray.set!, ByteArray.size]

theorem ba_get!_set! (b : ByteArray) (i j : Nat) (v : UInt8) :
    (b.set! i v).get! j = if i = j ∧ i < b.size then v else b.get! j := by
  cases b with
  | mk d =>
    simp only [ba_get!, ByteArray.set!, ByteArray.size, Array.set!_eq_setIfInBounds,
      Array.getElem?_setIfInBounds]
    by_cases hij : i = j
    · subst hij
      by_cases hi : i < d.size
      · simp [hi]
      · simp [hi]
    · simp [hij]

theorem ba_get!_of_le (b : ByteArray) (i : Nat) (h : b.size ≤ i) : b.get! i = 0 := by
  cases b with
  | mk d =>
    have : d.size ≤ i := h
    simp [ba_get!, Array.getElem?_eq_none this]

theorem ba_ext (a b : ByteArray) (hs : a.size = b.size) (h : ∀ i, i < a.size → a.get! i = b.get! i) : a = b := by
  cases a with
  | mk da =>
    cases b with
    | mk db =>
      have hs' : da.size = db.size := hs
      congr 1
      apply Array.ext hs'
      intro i h1 h2
      have := h i h1
      simp only [ba_get!] at this
      rw [Array.getElem?_eq_getElem h1, Array.getElem?_eq_getElem h2] at this
      simpa using this

/-! ### little-endian writes and reads -/

theorem size_writeLE (b : ByteArray) (ea n v : Nat) : (writeLE b ea n v).size = b.size := by
  induction n generalizing b ea v with
  | zero => rfl
  | succ n ih => simp [writeLE, ih]

theorem get!_writeLE_of_lt (b : ByteArray) (ea n v j : Nat) (h : j < ea) :
    (writeLE b ea n v).get! j = b.get! j := by
  induction n generalizing b ea v with
  | zero => rfl
  | succ n ih =>
    simp only [writeLE]
    rw [ih _ _ _ (by omega), ba_get!_set!]
    have : ¬ (ea = j ∧ ea < b.size) := by omega
    simp [this]

theorem get!_writeLE_of_ge (b : ByteArray) (ea n v j : Nat) (h : ea + n ≤ j) :
    (writeLE b ea n v).get! j = b.get! j := by
  induction n generalizing b ea v with
  | zero => rfl
  | succ n ih =>
    simp only [writeLE]
    rw [ih _ _ _ (by omega), ba_get!_set!]
    have : ¬ (ea = j ∧ ea < b.size) := by omega
    simp [this]

theorem get!_writeLE_in (b : ByteArray) (ea n v i : Nat) (h : ea + n ≤ b.size) (hi : i < n) :
    (writeLE b ea n v).get! (ea + i) = UInt8.ofNat (v / 256 ^ i % 256) := by
  induction n generalizing b ea v i with
  | zero => omega
  | succ n ih =>
    simp only [writeLE]
    cases i with
    | zero =>
      rw [Nat.add_zero, get!_writeLE_of_lt _ _ _ _ _ (by omega), ba_get!_set!]
      have : ea = ea ∧ ea < b.size := ⟨rfl, by omega⟩
      simp [this]
    | succ i =>
      have e : ea + (i + 1) = (ea + 1) + i := by omega
      rw [e, ih _ _ _ _ (by rw [ba_size_set!]; omega) (by omega)]
      rw [Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]

/-- every byte after a write (bytes of the value that fall outside the array are dropped) -/
theorem get!_writeLE (b : ByteArray) (ea n v j : Nat) :
    (writeLE b ea n v).get! j =
      if ea ≤ j ∧ j < ea + n ∧ j < b.size then UInt8.ofNat (v / 256 ^ (j - ea) % 256) else b.get! j := by
  induction n generalizing b ea v with
  | zero =>
    have : ¬ (ea ≤ j ∧ j < ea + 0 ∧ j < b.size) := by omega
    rw [if_neg this]; rfl
  | succ n ih =>
    simp only [writeLE]
    rw [ih, ba_size_set!, ba_get!_set!]
    by_cases h0 : ea = j
    · subst h0
      have c1 : ¬ (ea + 1 ≤ ea ∧ ea < ea + 1 + n ∧ ea < b.size) := by omega
      rw [if_neg c1]
      by_cases hb : ea < b.size
      · rw [if_pos ⟨rfl, hb⟩, if_pos (show ea ≤ ea ∧ ea < ea + (n + 1) ∧ ea < b.size by omega)]
        simp
      · rw [if_neg (show ¬ (ea = ea ∧ ea < b.size) by omega),
          if_neg (show ¬ (ea ≤ ea ∧ ea < ea + (n + 1) ∧ ea < b.size) by omega)]
    · rw [if_neg (show ¬ (ea = j ∧ ea < b.size) by omega)]
      by_cases c : ea + 1 ≤ j ∧ j < ea + 1 + n ∧ j < b.size
      · rw [if_pos c, if_pos (show ea ≤ j ∧ j < ea + (n + 1) ∧ j < b.size by omega)]
        rw [Nat.div_div_eq_div_mul, show j - ea = (j - (ea + 1)) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
      · rw [if_neg c, if_neg (show ¬ (ea ≤ j ∧ j < ea + (n + 1) ∧ j < b.size) by omega)]

theorem readLE_congr (b b' : ByteArray) (ea n : Nat)
    (h : ∀ i, i < n → b.get! (ea + i) = b'.get! (ea + i)) : readLE b ea n = readLE b' ea n := by
  induction n generalizing ea with
  | zero => rfl
  | succ n ih =>
    simp only [readLE]
    have h0 := h 0 (by omega)
    rw [Nat.add_zero] at h0
    rw [h0, ih (ea + 1) (fun i hi => by have := h (i + 1) (by omega); rwa [show ea + (i + 1) = ea + 1 + i by omega] at this)]

theorem readLE_lt (b : ByteArray) (ea n : Nat) : readLE b ea n < 256 ^ n := by
  induction n generalizing ea with
  | zero => simp [readLE]
  | succ n ih =>
    simp only [readLE]
    have h1 := ih (ea + 1)
    have h2 : (b.get! ea).toNat < 256 := (b.get! ea).toNat_lt
    rw [Nat.pow_succ]
    omega

theorem readLE_writeLE_same (b : ByteArray) (ea n v : Nat) (h : ea + n ≤ b.size) :
    readLE (writeLE b ea n v) ea n = v % 256 ^ n := by
  induction n generalizing b ea v with
  | zero => simp [readLE, Nat.mod_one]
  | succ n ih =>
    simp only [readLE, writeLE]
    rw [get!_writeLE_of_lt _ _ _ _ _ (by omega), ba_get!_set!]
    have : ea = ea ∧ ea < b.size := ⟨rfl, by omega⟩
    simp only [this, and_self, ite_true]
    rw [ih _ _ _ (by rw [ba_size_set!]; omega), Nat.pow_succ, Nat.mul_comm (256 ^ n) 256, Nat.mod_mul]
    simp

theorem readLE_writeLE_disjoint (b : ByteArray) (ea n eb k v : Nat) (h : ea + n ≤ eb ∨ eb + k ≤ ea) :
    readLE (writeLE b eb k v) ea n = readLE b ea n := by
  apply readLE_congr
  intro i hi
  cases h with
  | inl h => exact get!_writeLE_of_lt _ _ _ _ _ (by omega)
  | inr h => exact get!_writeLE_of_ge _ _ _ _ _ (by omega)

/-- a little-endian read is the sum of its bytes -/
theorem readLE_succ' (b : ByteArray) (ea n : Nat) :
    readLE b ea (n + 1) = readLE b ea n + 256 ^ n * (b.get! (ea + n)).toNat := by
  induction n generalizing ea with
  | zero => simp [readLE]
  | succ n ih =>
    rw [readLE, ih (ea + 1), readLE, show ea + 1 + n = ea + (n + 1) by omega, Nat.pow_succ]
    simp only [Nat.mul_add, Nat.add_assoc, Nat.mul_assoc, Nat.mul_comm]

/-! ### fill -/

theorem size_fillBytes (b : ByteArray) (ea : Nat) (v : UInt8) (n : Nat) : (fillBytes b ea v n).size = b.size := by
  induction n generalizing b ea with
  | zero => rfl
  | succ n ih => simp [fillBytes, ih]

theorem get!_fillBytes (b : ByteArray) (ea : Nat) (v : UInt8) (n j : Nat) (h : ea + n ≤ b.size) :
    (fillBytes b ea v n).get! j = if ea ≤ j ∧ j < ea + n then v else b.get! j := by
  induction n generalizing b ea with
  | zero =>
    have : ¬ (ea ≤ j ∧ j < ea + 0) := by omega
    rw [if_neg this]; rfl
  | succ n ih =>
    simp only [fillBytes]
    rw [ih _ _ (by rw [ba_size_set!]; omega), ba_get!_set!]
    by_cases h1 : ea + 1 ≤ j ∧ j < ea + 1 + n
    · have h2 : ea ≤ j ∧ j < ea + (n + 1) := by omega
      simp [h1, h2]
    · by_cases h3 : ea = j
      · subst h3
        have h4 : ea = ea ∧ ea < b.size := ⟨rfl, by omega⟩
        have h5 : ea ≤ ea ∧ ea < ea + (n + 1) := by omega
        simp [h1, h4, h5]
      · have h4 : ¬ (ea = j ∧ ea < b.size) := by omega
        have h5 : ¬ (ea ≤ j ∧ j < ea + (n + 1)) := by omega
        simp [h1, h4, h5]

/-! ### copy -/

theorem size_copySlice (b : ByteArray) (s d n : Nat) (hs : s + n ≤ b.size) (hd : d + n ≤ b.size) :
    (b.copySlice s b d n).size = b.size := by
  cases b with
  | mk a =>
    have hs' : s + n ≤ a.size := hs
    have hd' : d + n ≤ a.size := hd
    simp only [ByteArray.copySlice, ByteArray.size, Array.size_append, Array.size_extract]
    omega

theorem get!_copySlice (b : ByteArray) (s d n j : Nat) (hs : s + n ≤ b.size) (hd : d + n ≤ b.size) :
    (b.copySlice s b d n).get! j = if d ≤ j ∧ j < d + n then b.get! (s + (j - d)) else b.get! j := by
  cases b with
  | mk a =>
    have hs' : s + n ≤ a.size := hs
    have hd' : d + n ≤ a.size := hd
    simp only [ba_get!, ByteArray.copySlice, Array.getElem?_append, Array.getElem?_extract,
      Array.size_append, Array.size_extract]
    have e1 : min d a.size - 0 = d := by omega
    have e2 : min (s + n) a.size - s = n := by omega
    have e3 : min n (a.size - s) = n := by omega
    rw [e1, e2, e3]
    by_cases h1 : j < d
    · rw [if_neg (show ¬ (d ≤ j ∧ j < d + n) by omega), if_pos (show j < d + n by omega), if_pos h1,
        if_pos (show j < d by omega)]
      simp
    · by_cases h2 : j < d + n
      · rw [if_pos (show d ≤ j ∧ j < d + n by omega), if_pos h2, if_neg h1, if_pos (show j - d < n by omega)]
      · rw [if_neg (show ¬ (d ≤ j ∧ j < d + n) by omega), if_neg h2]
        by_cases h4 : j < a.size
        · rw [if_pos (show j - (d + n) < min a.size a.size - (d + n) by omega),
            show d + n + (j - (d + n)) = j by omega]
        · rw [if_neg (show ¬ (j - (d + n) < min a.size a.size - (d + n)) by omega),
            Array.getElem?_eq_none (show a.size ≤ j by omega)]

end Mem
end Wasm2Lean
