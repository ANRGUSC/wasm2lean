import Std

/-! Canonical one-column integer query for the binary interval guard.
    The decimal tails have equal length and may differ at every digit. -/

namespace IntervalGuard

abbrev Digit := Fin 10

def ascii (d : Digit) : UInt8 := UInt8.ofNat (48 + d.val)

def decimal : List Digit → Nat
  | [] => 0
  | d :: ds => d.val * 10 ^ ds.length + decimal ds

theorem decimal_lt (ds : List Digit) : decimal ds < 10 ^ ds.length := by
  induction ds with
  | nil => decide
  | cons d ds ih =>
    have hb := Nat.mul_le_mul_right (10 ^ ds.length) (show d.val ≤ 9 from by omega)
    rw [decimal, List.length_cons, Nat.pow_succ]
    omega

structure Bounds where
  hi : Digit
  lo : Digit
  left : List Digit
  right : List Digit
  same : left.length = right.length
  positiveHi : hi.val > 0
  positiveLo : lo.val > 0

def Bounds.upper (q : Bounds) : Int := decimal (q.hi :: q.left)
def Bounds.lower (q : Bounds) : Int := decimal (q.lo :: q.right)

theorem Bounds.separated (q : Bounds) (h : q.hi.val < q.lo.val) : q.upper < q.lower := by
  have hmul := Nat.mul_le_mul_right (10 ^ q.left.length) h
  have hsmall := decimal_lt q.left
  change (q.hi.val + 1) * _ ≤ _ at hmul
  rw [Nat.add_mul, Nat.one_mul] at hmul
  simp only [upper, lower, decimal, ← q.same]
  omega

def text (s : String) : List UInt8 := s.toUTF8.data.toList

def pre := text r#"{"schema": "vesper-kernel-obligations/1", "obligations": [{"key": "000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f", "kind": "integer", "columns": 1, "rows": [{"coefficients": [1], "bound": "#
def mid := text r#"}, {"coefficients": [-1], "bound": -"#
def post := text r#"}]}], "sourceAxioms": []}"#

def Bounds.bytes (q : Bounds) : List UInt8 :=
  pre ++ (ascii q.hi :: (q.left.map ascii ++ mid ++
    (ascii q.lo :: (q.right.map ascii ++ post))))

theorem pre_length : pre.length = 207 := by decide +kernel
theorem mid_length : mid.length = 36 := by decide +kernel
theorem post_length : post.length = 25 := by decide +kernel

theorem Bounds.size (q : Bounds) : q.bytes.length = 270 + 2 * q.left.length := by
  simp only [bytes, List.length_append, List.length_cons, List.length_map,
    pre_length, mid_length, post_length, ← q.same]
  omega

theorem Bounds.first (q : Bounds) : q.bytes[207]? = some (ascii q.hi) := by
  unfold bytes
  rw [List.getElem?_append_right (by rw [pre_length]; exact Nat.le_refl _), pre_length]
  rfl

theorem Bounds.second (q : Bounds) :
    q.bytes[244 + q.left.length]? = some (ascii q.lo) := by
  unfold bytes
  rw [List.getElem?_append_right (by rw [pre_length]; omega), pre_length]
  rw [show 244 + q.left.length - 207 = (36 + q.left.length) + 1 by omega]
  rw [List.getElem?_cons_succ, List.getElem?_append_right (by
    simp only [List.length_append, List.length_map, mid_length]; omega)]
  rw [List.length_append, List.length_map, mid_length,
    show 36 + q.left.length - (q.left.length + 36) = 0 by omega]
  rfl

end IntervalGuard
