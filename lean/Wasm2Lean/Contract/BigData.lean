/-
  Wasm2Lean.Contract.BigData — what the kernel has to know about large data segments.

  The number that stands for a data segment, that its bytes are bytes, and that a new instance holds them are computations on the
  list of bytes: with every byte the kernel makes a number as long as the rest of the segment, which is quadratic.  The module file is a
  tree of blocks of 256 bytes (`Decode.File`), so here the number is put together from the blocks, halves first, and the statements
  about the bytes follow from theorems.
-/
import Wasm2Lean.Contract.Witness
import Wasm2Lean.Slice
namespace Wasm2Lean.Contract
open Decode (File)

theorem bigLE_nil : bigLE [] = 0 := rfl
theorem bigLE_cons (b : Nat) (r : List Nat) : bigLE (b :: r) = b + 256 * bigLE r := rfl
theorem bigLE_byte : ∀ (l : List Nat), (∀ b ∈ l, b < 256) → ∀ i, bigLE l / 256 ^ i % 256 = l.getD i 0
  | [], _, i => by simp [bigLE_nil]
  | b :: r, h, 0 => by
    have := h b (List.mem_cons_self ..)
    rw [bigLE_cons, Nat.pow_zero, Nat.div_one, List.getD_cons_zero]; omega
  | b :: r, h, i+1 => by
    have hb := h b (List.mem_cons_self ..)
    rw [bigLE_cons, List.getD_cons_succ, Nat.pow_succ', ← Nat.div_div_eq_div_mul, show (b + 256 * bigLE r) / 256 = bigLE r by omega]
    exact bigLE_byte r (fun x hx => h x (List.mem_cons_of_mem _ hx)) i

/-- numbers with the same bytes are equal -/
theorem eq_of_bytes : ∀ (n x y : Nat), x < 256 ^ n → y < 256 ^ n → (∀ i, i < n → x / 256 ^ i % 256 = y / 256 ^ i % 256) → x = y
  | 0, x, y, hx, hy, _ => by simp at hx hy; omega
  | n+1, x, y, hx, hy, h => by
    have h0 := h 0 (Nat.succ_pos _)
    simp only [Nat.pow_zero, Nat.div_one] at h0
    have h1 := eq_of_bytes n (x / 256) (y / 256) (by rw [Nat.pow_succ] at hx; omega) (by rw [Nat.pow_succ] at hy; omega) fun i hi => by
      have := h (i+1) (by omega)
      rwa [Nat.pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at this
    omega
theorem bigLE_lt : ∀ (l : List Nat), (∀ b ∈ l, b < 256) → bigLE l < 256 ^ l.length
  | [], _ => by simp [bigLE_nil]
  | b :: r, h => by
    have hb := h b (List.mem_cons_self ..)
    have := bigLE_lt r fun x hx => h x (List.mem_cons_of_mem _ hx)
    rw [bigLE_cons, List.length_cons, Nat.pow_succ]; omega

/-- `2 ^ n` blocks from block `j` on as one number -/
def packF (F : File) : Nat → Nat → Nat
  | 0, j => Nat.mod (F.block j) (2 ^ 2048)
  | n+1, j => Nat.add (packF F n j) (Nat.mul (2 ^ (2048 * 2 ^ n)) (packF F n (j + 2 ^ n)))

theorem pow256 (n : Nat) : 256 ^ n = 2 ^ (8 * n) := by rw [Nat.pow_mul]

theorem packF_lt (F : File) : ∀ n j, packF F n j < 256 ^ (256 * 2 ^ n)
  | 0, j => by rw [pow256]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
  | n+1, j => by
    have h1 := packF_lt F n j
    have h2 := packF_lt F n (j + 2 ^ n)
    rw [pow256, show 8 * (256 * 2 ^ n) = 2048 * 2 ^ n by omega] at h1 h2
    rw [pow256, show 8 * (256 * 2 ^ (n+1)) = 2048 * 2 ^ n + 2048 * 2 ^ n by rw [Nat.pow_succ]; omega, Nat.pow_add]
    show packF F n j + 2 ^ (2048 * 2 ^ n) * packF F n (j + 2 ^ n) < _
    generalize 2 ^ (2048 * 2 ^ n) = p at *
    calc _ < p + p * packF F n (j + 2 ^ n) := by omega
      _ = p * (packF F n (j + 2 ^ n) + 1) := by rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
      _ ≤ p * p := Nat.mul_le_mul_left _ h2

theorem packF_byte (F : File) : ∀ n j i, i < 256 * 2 ^ n → packF F n j / 256 ^ i % 256 = F.block (j + i / 256) / 256 ^ (i % 256) % 256
  | 0, j, i, h => by
    have h : i < 256 := by simpa using h
    show F.block j % 2 ^ 2048 / 256 ^ i % 256 = _
    rw [show i / 256 = 0 by omega, Nat.add_zero, Nat.mod_eq_of_lt h, pow256, show (2:Nat) ^ 2048 = 2 ^ (8 * i) * 2 ^ (2048 - 8 * i) by
      rw [← Nat.pow_add, show 8 * i + (2048 - 8 * i) = 2048 by omega], Nat.mod_mul_right_div_self, show 2048 - 8 * i = 8 + (2040 - 8 * i) by omega, Nat.pow_add]
    exact Nat.mod_mul_right_mod _ (2 ^ 8) _
  | n+1, j, i, h => by
    have h1 := packF_lt F n j
    show (packF F n j + 2 ^ (2048 * 2 ^ n) * packF F n (j + 2 ^ n)) / 256 ^ i % 256 = _
    rw [show 2 ^ (2048 * 2 ^ n) = 256 ^ (256 * 2 ^ n) by rw [pow256]; congr 1; omega]
    by_cases hi : i < 256 * 2 ^ n
    · rw [← packF_byte F n j i hi]
      have e : 256 ^ (256 * 2 ^ n) = 256 ^ i * (256 * 256 ^ (256 * 2 ^ n - i - 1)) := by
        rw [← Nat.pow_succ', ← Nat.pow_add]; congr 1; omega
      rw [e, Nat.mul_assoc, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)), Nat.mul_assoc, Nat.add_mul_mod_self_left]
    · have h2 := packF_byte F n (j + 2 ^ n) (i - 256 * 2 ^ n) (by rw [Nat.pow_succ] at h; omega)
      have e : 256 ^ i = 256 ^ (256 * 2 ^ n) * 256 ^ (i - 256 * 2 ^ n) := by rw [← Nat.pow_add]; congr 1; omega
      rw [e, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)), Nat.div_eq_of_lt h1, Nat.zero_add, h2]
      generalize 2 ^ n = p at *
      rw [show j + p + (i - 256 * p) / 256 = j + i / 256 by omega, show (i - 256 * p) % 256 = i % 256 by omega]

/-- one byte of a range of the file -/
theorem sl_byte (F : File) (a b i : Nat) (hb : b ≤ F.len) (hi : i < b - a) :
    (F.sl a b [])[i]? = some (F.block ((a + i) / 256) / 256 ^ ((a + i) % 256) % 256) := by
  have h := File.take_drop_block F (a + i) 1 (by omega) (by omega) (by omega)
  have h' := congrArg (fun l => l[0]?) h
  simp only [File.sl, List.append_nil]
  rw [List.getElem?_take_of_lt hi, List.getElem?_drop]
  simpa [unpackBytes] using h'

/-- The number of the bytes `[a, b)` of the file is `V`, made of the `2 ^ n` blocks from the one with byte `a` on. -/
theorem slx_big {F : File} {a b n V : Nat} (hc : (Nat.ble a b && Nat.ble b F.len && Nat.ble (a % 256 + (b - a)) (256 * 2 ^ n)) = true)
    (hV : Nat.beq (Nat.land (Nat.shiftRight (packF F n (a / 256)) (8 * (a % 256))) (2 ^ (8 * (b - a)) - 1)) V = true) :
    bigLE (F.slx a b []) = V ∧ (F.slx a b []).length = b - a ∧ ((F.slx a b []).all fun x => Nat.blt x 256) = true := by
  simp only [Bool.and_eq_true] at hc
  have h1 := Nat.le_of_ble_eq_true hc.1.1
  have h2 := Nat.le_of_ble_eq_true hc.1.2
  have h3 := Nat.le_of_ble_eq_true hc.2
  rw [File.slx_eq F a b [] h1 h2]
  have hlen := File.sl_length F a b h1 h2
  have hall : ∀ x ∈ F.sl a b [], x < 256 := by
    intro x hx
    obtain ⟨i, hi, e⟩ := List.getElem_of_mem hx
    have := sl_byte F a b i h2 (by rw [← hlen]; exact hi)
    rw [List.getElem?_eq_getElem hi, e] at this
    rw [Option.some.inj this]; exact Nat.mod_lt _ (by decide)
  refine ⟨?_, hlen, List.all_eq_true.mpr fun x hx => Nat.ble_eq_true_of_le (hall x hx)⟩
  have hV : (packF F n (a / 256) >>> (8 * (a % 256))) &&& (2 ^ (8 * (b - a)) - 1) = V := Nat.eq_of_beq_eq_true hV
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, ← pow256, ← pow256] at hV
  have hl := bigLE_lt _ hall
  rw [hlen] at hl
  apply eq_of_bytes (b - a) _ _ hl (by rw [← hV]; exact Nat.mod_lt _ (Nat.pow_pos (by decide)))
  intro i hi
  rw [bigLE_byte _ hall i, ← hV, List.getD_eq_getElem?_getD, sl_byte F a b i h2 hi, Option.getD_some]
  have e : 256 ^ (b - a) = 256 ^ i * (256 * 256 ^ (b - a - i - 1)) := by rw [← Nat.pow_succ', ← Nat.pow_add]; congr 1; omega
  rw [e, Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod, Nat.div_div_eq_div_mul, ← Nat.pow_add, packF_byte F n _ _ (by omega),
    show a / 256 + (a % 256 + i) / 256 = (a + i) / 256 by omega, show (a % 256 + i) % 256 = (a + i) % 256 by omega]

/-! ### the three statements about all segments -/

/-- `romOf`, by the list of segments -/
def romL (ds : List Data) : List (Nat × Nat × Nat) := ds.filterMap fun d => match d.mode with
  | .active _ (.cons (.i32Const o) .nil) => some (o.toNat, d.bytes.length, bigLE d.bytes)
  | _ => none
theorem romL_nil : romL [] = [] := rfl
theorem romL_cons {i : Nat} {o : BitVec 32} {bs : List Nat} {ds : List Data} {r : List (Nat × Nat × Nat)} {n V : Nat}
    (h1 : bigLE bs = V) (h2 : bs.length = n) (h3 : romL ds = r) :
    romL (⟨.active i (.cons (.i32Const o) .nil), bs⟩ :: ds) = (o.toNat, n, V) :: r := by
  subst h1 h2 h3; rfl
theorem romA_true {g : List Nat} {m : Module} {r : List (Nat × Nat × Nat)} (h : romL m.datas = r) : r = romA ⟨g, true⟩ m := h.symm

def small (bs : List Nat) : Bool := bs.all fun x => Nat.blt x 256
theorem small_nil : ([].all fun d : Data => small d.bytes) = true := rfl
theorem small_cons {m : SegMode} {bs : List Nat} {ds : List Data} (h : small bs = true) (h' : (ds.all fun d => small d.bytes) = true) :
    ((⟨m, bs⟩ :: ds).all fun d => small d.bytes) = true := by
  rw [List.all_cons, h', Bool.and_true]; exact h

/-- the segments `ds` in the memory that `rom` describes (`datChk` of a module) -/
def chkL (rom : List (Nat × Nat × Nat)) (hb : Nat) (ds : List Data) : Bool := ds.all fun d => match d.mode with
  | .active _ (.cons (.i32Const o) .nil) => datB rom hb d.bytes o.toNat
  | _ => true
theorem chkL_nil {rom hb} : chkL rom hb [] = true := rfl
theorem datB_all {rom : List (Nat × Nat × Nat)} {hb : Nat} : ∀ (l : List Nat) (a : Nat), a + l.length ≤ hb →
    (∀ i, i < l.length → romB rom (a + i) = some (l.getD i 0 % 256)) → datB rom hb l a = true
  | [], _, _, _ => rfl
  | b :: r, a, h, h' => by
    rw [List.length_cons] at h
    have h0 := h' 0 (by rw [List.length_cons]; omega)
    rw [Nat.add_zero, List.getD_cons_zero] at h0
    have h1 := datB_all (rom := rom) (hb := hb) r (a + 1) (by omega) fun i hi => by
      have := h' (i + 1) (by rw [List.length_cons]; omega)
      rwa [List.getD_cons_succ, show a + (i + 1) = a + 1 + i by omega] at this
    simp only [datB, h0, Bool.and_eq_true]
    exact ⟨⟨Nat.beq_refl _, show Nat.ble (a + 1) hb = true from Nat.ble_eq_true_of_le (by omega)⟩, h1⟩
theorem chkL_cons {rom : List (Nat × Nat × Nat)} {hb i : Nat} {o : BitVec 32} {bs : List Nat} {ds : List Data} {n V : Nat}
    (h1 : bigLE bs = V) (h2 : bs.length = n) (h3 : small bs = true) (h4 : Nat.ble (o.toNat + n) hb = true)
    (h5 : (match romS rom o.toNat n with | some v => Nat.beq (Nat.land v (2 ^ (8 * n) - 1)) V | none => false) = true) (h6 : chkL rom hb ds = true) :
    chkL rom hb (⟨.active i (.cons (.i32Const o) .nil), bs⟩ :: ds) = true := by
  have hall : ∀ b ∈ bs, b < 256 := fun b hb => Nat.le_of_ble_eq_true (List.all_eq_true.mp h3 b hb)
  have key : datB rom hb bs o.toNat = true := by
    refine datB_all bs _ (by rw [h2]; exact Nat.le_of_ble_eq_true h4) fun j hj => ?_
    rw [h2] at hj
    split at h5
    · rename_i v hv
      rw [romS_ok hv j hj, ← bigLE_byte bs hall j, h1, ← Nat.eq_of_beq_eq_true h5]
      congr 1
      show v >>> (8 * j) % 256 = (v &&& (2 ^ (8 * n) - 1)) / 256 ^ j % 256 % 256
      rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, ← pow256, ← pow256, Nat.mod_mod,
        show 256 ^ n = 256 ^ j * (256 * 256 ^ (n - j - 1)) by rw [← Nat.pow_succ', ← Nat.pow_add]; congr 1; omega,
        Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod]
    · cases h5
  show ((datB rom hb bs o.toNat) && chkL rom hb ds) = true
  rw [key, h6]; rfl
theorem datChk_of {m : Module} {hb : Nat} {rom : List (Nat × Nat × Nat)} (h : romL m.datas = rom) (h' : chkL rom hb m.datas = true) : datChk m hb = true := by
  subst h; exact h'

end Wasm2Lean.Contract
