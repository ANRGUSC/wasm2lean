/-
  Wasm2Lean.Slice — a file as one literal, and byte ranges of it.

  Nothing here is trusted.  A module file is written once, as a balanced tree of
  256-byte numeric literals (`Blob`).  `File.bytes` is the byte list the decode
  certificate is about.  Every fact of the certificate then talks about a byte
  range `[a, b)` of that file, `File.sl a b`, which is specified with `drop` and
  `take` and is never unfolded when facts are composed.  Only the leaves of the
  certificate look at bytes: there the kernel evaluates `File.slx a b`, which reads
  the blocks the range touches (a tree descent and a division per block), and
  `File.slx_eq` says that this is the range.

  Consequences: no byte string appears twice in a certificate, byte strings that are
  only copied or skipped (data segments, custom sections) are never unpacked, and no
  kernel computation is longer than one leaf.
-/
import Wasm2Lean.Basic
namespace Wasm2Lean
namespace Decode

/-- A file: 256-byte blocks (least significant byte first) at the leaves of a
    binary tree of some depth; leaf `i` is reached by the bits of `i`, most
    significant first. -/
inductive Blob where
  | leaf (x : Nat)
  | node (l r : Blob)

def Blob.get : Blob → Nat → Nat → Nat
  | .leaf x, _, _ => x
  | .node l r, d, i =>
    if i < 2 ^ (d - 1) then l.get (d - 1) i else r.get (d - 1) (i - 2 ^ (d - 1))

structure File where
  tree : Blob
  depth : Nat
  len : Nat

namespace File

def block (F : File) (j : Nat) : Nat := F.tree.get F.depth j

/-- `k` blocks from block `j` on, unpacked -/
def blocksFrom (F : File) : Nat → Nat → List Nat
  | 0, _ => []
  | k+1, j => unpackBytes 256 (F.block j) (F.blocksFrom k (j + 1))

/-- The bytes of the file. -/
def bytes (F : File) : List Nat := (F.blocksFrom ((F.len + 255) / 256) 0).take F.len

/-- The bytes `[a, b)` of the file, in front of `rest` (specification). -/
def sl (F : File) (a b : Nat) (rest : List Nat) : List Nat := (F.bytes.drop a).take (b - a) ++ rest

/-- `n` bytes from offset `a` on, in front of `rest`, read block by block (`f`: an
    upper bound on the number of blocks touched). -/
def sle (F : File) : Nat → Nat → Nat → List Nat → List Nat
  | 0, _, _, rest => rest
  | f+1, a, n, rest =>
    if n = 0 then rest
    else unpackBytes (min (256 - a % 256) n) (F.block (a / 256) / 256 ^ (a % 256))
           (F.sle f (a + min (256 - a % 256) n) (n - min (256 - a % 256) n) rest)

/-- The bytes `[a, b)` of the file, in front of `rest` (what the kernel evaluates). -/
def slx (F : File) (a b : Nat) (rest : List Nat) : List Nat :=
  F.sle ((a % 256 + (b - a)) / 256 + 1) a (b - a) rest

end File

/-! ### unpackBytes -/

theorem unpackBytes_app (n x : Nat) (rest : List Nat) :
    unpackBytes n x rest = unpackBytes n x [] ++ rest := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp only [unpackBytes, List.cons_append]; rw [ih]

theorem unpackBytes_len (n x : Nat) : (unpackBytes n x []).length = n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp only [unpackBytes, List.length_cons, ih]

theorem unpackBytes_split (o n x : Nat) (rest : List Nat) :
    unpackBytes (o + n) x rest = unpackBytes o x (unpackBytes n (x / 256 ^ o) rest) := by
  induction o generalizing x with
  | zero => simp [unpackBytes]
  | succ o ih =>
    have e : o + 1 + n = (o + n) + 1 := by omega
    rw [e]
    simp only [unpackBytes]
    rw [ih (x / 256)]
    have e2 : x / 256 / 256 ^ o = x / 256 ^ (o + 1) := by
      rw [Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]
    rw [e2]

theorem take_unpackBytes (k m y : Nat) (h : k ≤ m) : (unpackBytes m y []).take k = unpackBytes k y [] := by
  induction k generalizing m y with
  | zero => simp [unpackBytes]
  | succ k ih =>
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    simp only [unpackBytes, List.take_succ_cons]
    rw [ih m' (y / 256) (by omega)]

theorem drop_unpackBytes (o m x : Nat) (h : o ≤ m) :
    (unpackBytes m x []).drop o = unpackBytes (m - o) (x / 256 ^ o) [] := by
  have e : m = o + (m - o) := by omega
  have h1 : unpackBytes m x [] = unpackBytes o x [] ++ unpackBytes (m - o) (x / 256 ^ o) [] := by
    conv => lhs; rw [e]
    rw [unpackBytes_split, unpackBytes_app]
  rw [h1, List.drop_append_of_le_length (by rw [unpackBytes_len]; exact Nat.le_refl _)]
  rw [List.drop_of_length_le (by rw [unpackBytes_len]; exact Nat.le_refl _)]
  rfl

namespace File

/-! ### blocks -/

theorem blocksFrom_length (F : File) (k j : Nat) : (F.blocksFrom k j).length = 256 * k := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih =>
    simp only [blocksFrom]
    rw [unpackBytes_app, List.length_append, unpackBytes_len, ih]
    omega

theorem blocksFrom_add (F : File) (k1 k2 j : Nat) :
    F.blocksFrom (k1 + k2) j = F.blocksFrom k1 j ++ F.blocksFrom k2 (j + k1) := by
  induction k1 generalizing j with
  | zero => simp [blocksFrom]
  | succ k1 ih =>
    have e : k1 + 1 + k2 = (k1 + k2) + 1 := by omega
    rw [e]
    simp only [blocksFrom]
    rw [ih (j + 1), unpackBytes_app, unpackBytes_app 256 _ (F.blocksFrom k1 (j + 1)), List.append_assoc]
    have e2 : j + 1 + k1 = j + (k1 + 1) := by omega
    rw [e2]

theorem drop_blocksFrom (F : File) (K j o : Nat) (hj : j < K) (ho : o ≤ 256) :
    (F.blocksFrom K 0).drop (256 * j + o) =
      unpackBytes (256 - o) (F.block j / 256 ^ o) [] ++ F.blocksFrom (K - j - 1) (j + 1) := by
  have e : K = j + (1 + (K - j - 1)) := by omega
  conv => lhs; rw [e]
  rw [blocksFrom_add, blocksFrom_add]
  have hl : (F.blocksFrom j 0).length = 256 * j := blocksFrom_length F j 0
  rw [List.drop_append, List.drop_of_length_le (by omega), List.nil_append, hl]
  have e3 : 256 * j + o - 256 * j = o := by omega
  rw [e3]
  have hb : F.blocksFrom 1 (0 + j) = unpackBytes 256 (F.block j) [] := by
    simp [blocksFrom]
  rw [hb, List.drop_append_of_le_length (by rw [unpackBytes_len]; exact ho), drop_unpackBytes _ _ _ ho]
  have e4 : 0 + j + 1 = j + 1 := by omega
  rw [e4]

theorem bytes_length (F : File) : F.bytes.length = F.len := by
  simp only [bytes, List.length_take, blocksFrom_length]
  omega

/-- One step of `sle`: the bytes of a range that lies inside one block. -/
theorem take_drop_block (F : File) (a k : Nat) (hk : 1 ≤ k) (hk2 : k ≤ 256 - a % 256)
    (hlen : a + k ≤ F.len) :
    (F.bytes.drop a).take k = unpackBytes k (F.block (a / 256) / 256 ^ (a % 256)) [] := by
  have ha : a = 256 * (a / 256) + a % 256 := (Nat.div_add_mod a 256).symm
  have hj : a / 256 < (F.len + 255) / 256 := by omega
  have ho : a % 256 ≤ 256 := by omega
  have h1 : F.bytes.drop a = ((F.blocksFrom ((F.len + 255) / 256) 0).drop a).take (F.len - a) := by
    simp only [bytes, List.drop_take]
  rw [h1, List.take_take]
  have e : min k (F.len - a) = k := by omega
  rw [e]
  conv => lhs; rw [ha]
  rw [drop_blocksFrom F _ _ _ hj ho, List.take_append_of_le_length (by rw [unpackBytes_len]; exact hk2)]
  rw [take_unpackBytes _ _ _ hk2]

theorem sle_zero (F : File) (f a : Nat) (rest : List Nat) : F.sle f a 0 rest = rest := by
  cases f <;> simp [sle]

theorem sle_eq (F : File) : ∀ (f a n : Nat) (rest : List Nat), a + n ≤ F.len → a % 256 + n ≤ 256 * f →
    F.sle f a n rest = (F.bytes.drop a).take n ++ rest := by
  intro f
  induction f with
  | zero =>
    intro a n rest _ h2
    have : n = 0 := by omega
    subst this
    simp [sle]
  | succ f ih =>
    intro a n rest h1 h2
    by_cases hn : n = 0
    · subst hn; simp [sle]
    · simp only [sle, hn, ite_false]
      have hk1 : 1 ≤ min (256 - a % 256) n := by omega
      have hk2 : min (256 - a % 256) n ≤ 256 - a % 256 := Nat.min_le_left _ _
      have hk3 : min (256 - a % 256) n ≤ n := Nat.min_le_right _ _
      generalize hk : min (256 - a % 256) n = k at hk1 hk2 hk3 ⊢
      have hrec : F.sle f (a + k) (n - k) rest = (F.bytes.drop (a + k)).take (n - k) ++ rest := by
        by_cases hkn : k = n
        · subst hkn; simp [sle_zero]
        · have hlt : k < n := by omega
          have hfull : k = 256 - a % 256 := by omega
          have hmod : (a + k) % 256 = 0 := by omega
          exact ih (a + k) (n - k) rest (by omega) (by omega)
      rw [hrec, unpackBytes_app, ← take_drop_block F a k hk1 hk2 (by omega), ← List.append_assoc]
      congr 1
      have e : n = k + (n - k) := by omega
      conv => rhs; rw [e]
      rw [List.take_add, List.drop_drop]

theorem slx_eq (F : File) (a b : Nat) (rest : List Nat) (hab : a ≤ b) (hb : b ≤ F.len) :
    F.slx a b rest = F.sl a b rest := by
  simp only [slx, sl]
  exact sle_eq F _ a (b - a) rest (by omega) (by omega)

/-! ### ranges -/

theorem sl_split (F : File) (a m b : Nat) (rest : List Nat) (h1 : a ≤ m) (h2 : m ≤ b) :
    F.sl a b rest = F.sl a m (F.sl m b rest) := by
  simp only [sl]
  have e : b - a = (m - a) + (b - m) := by omega
  rw [e, List.take_add, List.drop_drop, List.append_assoc]
  have e2 : a + (m - a) = m := by omega
  rw [e2]

theorem sl_app (F : File) (a b : Nat) (rest : List Nat) : F.sl a b rest = F.sl a b [] ++ rest := by
  simp [sl]

theorem sl_length (F : File) (a b : Nat) (hab : a ≤ b) (hb : b ≤ F.len) : (F.sl a b []).length = b - a := by
  simp only [sl, List.append_nil, List.length_take, List.length_drop, bytes_length]
  omega

theorem sl_self (F : File) (a : Nat) (rest : List Nat) : F.sl a a rest = rest := by
  simp [sl]

theorem bytes_eq_sl (F : File) : F.bytes = F.sl 0 F.len [] := by
  simp only [sl, List.drop_zero, Nat.sub_zero, List.append_nil]
  rw [List.take_of_length_le (by rw [bytes_length]; exact Nat.le_refl _)]

end File
end Decode
end Wasm2Lean
