/-
  Wasm2Lean.Contract.Witness — the premises of a contract theorem can be met.

  For regions of any contents there is an instance that is ready for the call and has them in its
  memory, one after the other from the end of the module's own part on.
-/
import Wasm2Lean.Contract.Glue
set_option linter.unusedVariables false
namespace Wasm2Lean.Contract

/-- does the initial memory hold these bytes from `a` on? -/
def datB (rom : List (Nat × Nat × Nat)) (hb : Nat) : List Nat → Nat → Bool
  | [], _ => true
  | b :: r, a => (match romB rom a with | some x => Nat.beq x (Nat.mod b 256) | none => false) && Nat.blt a hb && datB rom hb r (Nat.add a 1)
/-- the data segments lie in `[0, hb)` and do not contradict each other -/
def datChk (m : Module) (hb : Nat) : Bool := m.datas.all fun d => match d.mode with
  | .active _ (.cons (.i32Const o) .nil) => datB (romOf m) hb d.bytes o.toNat
  | _ => true

theorem datB_ok {rom hb} : ∀ {l : List Nat} {a j b : Nat}, datB rom hb l a = true → l[j]? = some b → romB rom (a + j) = some (b % 256) ∧ a + j < hb
  | [], _, _, _, _, h => by simp at h
  | x :: r, a, 0, b, h, e => by
    simp only [datB, Bool.and_eq_true] at h
    obtain rfl : x = b := by simpa using e
    refine ⟨?_, Nat.le_of_ble_eq_true h.1.2⟩
    have h1 := h.1.1
    show romB rom a = _
    split at h1
    · rename_i y hy; rw [hy, Nat.eq_of_beq_eq_true h1]; rfl
    · cases h1
  | x :: r, a, j+1, b, h, e => by
    simp only [datB, Bool.and_eq_true] at h
    have := datB_ok (a := Nat.add a 1) (j := j) (b := b) h.2 (by simpa using e)
    rwa [show Nat.add a 1 + j = a + (j+1) by show a + 1 + j = _; omega] at this

def off : List Bs → Nat → Nat
  | r :: rs, k+1 => r.length + off rs k
  | _, _ => 0
def total : List Bs → Nat
  | [] => 0
  | r :: rs => r.length + total rs
def addrs (b : Nat) : List Bs → List (BitVec 32)
  | [] => []
  | r :: rs => .ofNat 32 b :: addrs (b + r.length) rs

theorem addrs_len : ∀ (rs : List Bs) b, (addrs b rs).length = rs.length
  | [], _ => rfl
  | r :: rs, b => by simp only [addrs, List.length_cons, addrs_len rs]
theorem addrs_get : ∀ (rs : List Bs) (b k : Nat), b + total rs < 2 ^ 32 → k < rs.length → ((addrs b rs).getD k 0).toNat = b + off rs k
  | [], _, _, _, h => by simp at h
  | r :: rs, b, 0, h, _ => by
    simp only [total] at h
    simp only [addrs, List.getD_cons_zero, off, BitVec.toNat_ofNat]; omega
  | r :: rs, b, k+1, h, hk => by
    simp only [total] at h
    simp only [addrs, List.getD_cons_succ, off]
    rw [addrs_get rs (b + r.length) k (by omega) (by simpa using hk)]; omega
theorem off_fit : ∀ (rs : List Bs) (k : Nat), k < rs.length → off rs k + (rs.getD k []).length ≤ total rs
  | [], _, h => by simp at h
  | r :: rs, 0, _ => by simp only [off, List.getD_cons_zero, total]; omega
  | r :: rs, k+1, h => by
    have := off_fit rs k (by simpa using h)
    simp only [off, List.getD_cons_succ, total]; omega
theorem off_apart : ∀ (rs : List Bs) (j k : Nat), j < k → k < rs.length → off rs j + (rs.getD j []).length ≤ off rs k
  | [], _, _, _, h => by simp at h
  | r :: rs, 0, k+1, _, h => by simp only [off, List.getD_cons_zero]; omega
  | r :: rs, j+1, k+1, h, h' => by
    have := off_apart rs j k (by omega) (by simpa using h')
    simp only [off, List.getD_cons_succ]; omega
  | r :: rs, _, 0, h, _ => by omega
theorem off_byte : ∀ (rs : List Bs) (k i : Nat), k < rs.length → i < (rs.getD k []).length → rs.flatten.getD (off rs k + i) 0 = (rs.getD k []).getD i 0
  | [], _, _, h, _ => by simp at h
  | r :: rs, 0, i, _, h => by
    simp only [List.getD_cons_zero] at h
    simp only [off, List.getD_cons_zero, List.flatten_cons, Nat.zero_add, List.getD_eq_getElem?_getD, List.getElem?_append_left h]; rfl
  | r :: rs, k+1, i, h, h' => by
    simp only [List.getD_cons_succ] at h'
    have := off_byte rs k i (by simpa using h) h'
    simp only [off, List.getD_cons_succ, List.flatten_cons, List.getD_eq_getElem?_getD] at this ⊢
    rw [List.getElem?_append_right (by omega), show r.length + off rs k + i - r.length = off rs k + i by omega, this]; rfl

/-- a memory of `n` bytes given by a function -/
def memOf (n : Nat) (f : Nat → UInt8) : Mem := ⟨⟨Array.ofFn (n := n) fun i => f i.val⟩, 65536⟩
theorem size_memOf (n f) : (memOf n f).size = n := by
  show (Array.ofFn (n := n) fun i => f i.val).size = n
  exact Array.size_ofFn
theorem byte_memOf {n f a} (h : a < n) : (memOf n f).byte a = f a := by
  show (Array.ofFn (n := n) fun i => f i.val)[a]! = f a
  rw [getElem!_pos _ a (by rw [Array.size_ofFn]; exact h), Array.getElem_ofFn]

theorem sameKind_refl (v : Value) : sameKind v v := by cases v <;> simp only [sameKind]
theorem gloOk0 (keep : List Nat) : ∀ (l : List Global) (i : Nat), GloOk keep i l (l.map fun g => constExpr [] g.init)
  | [], _ => trivial
  | g :: r, i => by
    refine ⟨?_, gloOk0 keep r (i+1)⟩
    split
    · exact sameKind_refl _
    · rfl

/-- a store as instantiation makes it, below `hb`: whole pages, every global at its start value, the bytes of the data segments, and
    zero elsewhere.  Above `hb` it says nothing. -/
def NewInstance (m : Module) (hb : Nat) (st : Store Unit) : Prop :=
  st.globals = globals0 m ∧ st.mem.size % 65536 = 0 ∧ ∀ a, a < hb → (st.mem.byte a).toNat = ((romB (romOf m) a).getD 0) % 256

/-- **An instance ready for the call with these regions exists**, and it is the new instance, so it is ready whatever a theorem
    assumes (`A`). -/
theorem ready_exists_all (m : Module) (hb : Nat) (hc : datChk m hb = true) (rs : List Bs) (h : hb + total rs < 2 ^ 32) :
    ∃ (st : Store Unit) (ps : List (BitVec 32)), (∀ A, Ready m hb A st) ∧ Placed hb st.mem ps rs ∧ NewInstance m hb st := by
  let N := 65536 * ((hb + total rs + 65535) / 65536)
  have hN : hb + total rs ≤ N ∧ N ≤ 2 ^ 32 ∧ N % 65536 = 0 := by
    refine ⟨?_, ?_, ?_⟩ <;> simp only [N] <;> omega
  let f : Nat → UInt8 := fun a => if a < hb then UInt8.ofNat ((romB (romOf m) a).getD 0) else UInt8.ofBitVec (rs.flatten.getD (a - hb) 0)
  refine ⟨⟨memOf N f, globals0 m, ⟨(), []⟩⟩, addrs hb rs, fun A => ⟨gloOk0 _ _ _, ?_, ?_, ?_⟩, ⟨addrs_len rs hb, ?_, ?_, ?_, ?_⟩, rfl, ?_, ?_⟩
  · show hb ≤ (memOf N f).size; rw [size_memOf]; omega
  · show (memOf N f).size ≤ _; rw [size_memOf]; exact hN.2.1
  · intro _ d hd i o hm j b hb'
    have := List.all_eq_true.mp hc d hd
    simp only [hm] at this
    obtain ⟨h1, h2⟩ := datB_ok this hb'
    show ((memOf N f).byte (o.toNat + j)).toNat = _
    rw [byte_memOf (by omega)]
    simp only [f, h2, ite_true, h1, Option.getD_some, UInt8.toNat_ofNat']
    omega
  · intro k hk; rw [addrs_get rs hb k h hk]; omega
  · intro k hk
    show _ ≤ (memOf N f).size
    rw [size_memOf, addrs_get rs hb k h hk]; have := off_fit rs k hk; omega
  · intro k i hk hi
    have := off_fit rs k hk
    show ((memOf N f).byte _).toBitVec = _
    rw [addrs_get rs hb k h hk, byte_memOf (by omega)]
    simp only [f, show ¬ hb + off rs k + i < hb by omega, ite_false, show hb + off rs k + i - hb = off rs k + i by omega]
    exact off_byte rs k i hk hi
  · intro j k hj hk hjk
    rw [addrs_get rs hb j h hj, addrs_get rs hb k h hk]
    rcases Nat.lt_or_gt_of_ne hjk with e | e
    · left; have := off_apart rs j k e hk; omega
    · right; have := off_apart rs k j e hj; omega
  · show (memOf N f).size % _ = 0; rw [size_memOf]; exact hN.2.2
  · intro a ha
    show ((memOf N f).byte a).toNat = _
    rw [byte_memOf (by omega)]
    simp only [f, ha, ite_true, UInt8.toNat_ofNat']
theorem ready_exists (m : Module) (hb : Nat) (A : Assume) (hc : datChk m hb = true) (rs : List Bs) (h : hb + total rs < 2 ^ 32) :
    ∃ (st : Store Unit) (ps : List (BitVec 32)), Ready m hb A st ∧ Placed hb st.mem ps rs ∧ st.mem.size % 65536 = 0 := by
  obtain ⟨st, ps, h1, h2⟩ := ready_exists_all m hb hc rs h
  exact ⟨st, ps, h1 A, h2.1, h2.2.2.1⟩

/-- scalars fit their declared width, computed -/
def typedB : List PK → List (BitVec 64) → Bool
  | [], [] => true
  | .sc w _ :: r, x :: xs => Nat.blt x.toNat (2 ^ w) && typedB r xs
  | .reg :: r, xs => typedB r xs
  | _, _ => false
theorem typedB_ok : ∀ {pk xs}, typedB pk xs = true → Typed pk xs
  | [], [], _ => trivial
  | [], _ :: _, h => by simp [typedB] at h
  | .sc w s :: r, [], h => by simp [typedB] at h
  | .sc w s :: r, x :: xs, h => by
    simp only [typedB, Bool.and_eq_true] at h
    exact ⟨Nat.le_of_ble_eq_true h.1, typedB_ok h.2⟩
  | .reg :: r, xs, h => by
    have h : typedB r xs = true := by cases xs <;> exact h
    have := typedB_ok h
    cases xs <;> exact this

/-- **The premises of `Holds` can be met together**: an intended input whose scalars fit, a ready
    instance, and its regions in memory. -/
def Meetable (m : Module) (hb : Nat) (A : Assume) (pk : List PK) (pre : List (BitVec 64) → List Bs → Bool) : Prop :=
  ∃ (xs : List (BitVec 64)) (rs : List Bs) (st : Store Unit) (ps : List (BitVec 32)),
    Typed pk xs ∧ pre xs rs = true ∧ Ready m hb A st ∧ Placed hb st.mem ps rs ∧ st.mem.size % 65536 = 0
theorem meetable {m hb A pk pre} (hc : datChk m hb = true) (xs : List (BitVec 64)) (rs : List Bs)
    (h : (pre xs rs && typedB pk xs && Nat.blt (Nat.add hb (total rs)) 4294967296) = true) : Meetable m hb A pk pre := by
  simp only [Bool.and_eq_true] at h
  obtain ⟨st, ps, h1, h2, h3⟩ := ready_exists m hb A hc rs (Nat.le_of_ble_eq_true h.2)
  exact ⟨xs, rs, st, ps, typedB_ok h.1.2, h.1.1, h1, h2, h3⟩

/-- **What `wasm2lean prove contract` proves**: the bytes decode to `m`, function `f` is exported as
    `name`, the premises can be met, and the function meets the contract. -/
def Fulfilled (bytes : List Nat) (m : Module) (name : List Nat) (f hb : Nat) (A : Assume) (own : List (Nat × Nat)) (pk : List PK)
    (ret : Option Nat) (pre : List (BitVec 64) → List Bs → Bool) (post : List (BitVec 64) → List Bs → BitVec 64 → List Bs → Bool) : Prop :=
  decode bytes = some m ∧ m.start = none ∧ (∃ e ∈ m.exports, e.name = name ∧ e.kind = 0 ∧ e.idx = f) ∧
  Meetable m hb A pk pre ∧ Holds m f hb A own pk ret pre post
theorem fulfilled {bytes m name f hb A own pk ret pre post} (h1 : decode bytes = some m) (h2 : m.start = none)
    (h3 : (m.exports.any fun e => decide (e.name = name ∧ e.kind = 0 ∧ e.idx = f)) = true)
    (h4 : Meetable m hb A pk pre) (h5 : Holds m f hb A own pk ret pre post) : Fulfilled bytes m name f hb A own pk ret pre post := by
  refine ⟨h1, h2, ?_, h4, h5⟩
  obtain ⟨e, he, h⟩ := List.any_eq_true.mp h3
  exact ⟨e, he, of_decide_eq_true h⟩
end Wasm2Lean.Contract
