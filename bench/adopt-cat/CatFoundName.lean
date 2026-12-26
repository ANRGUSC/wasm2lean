import CatFound
open Wasm2Lean CatLookup CatUtilityName
namespace CatFoundName
set_option Elab.async false
set_option maxHeartbeats 200000

theorem nameBytes (stdin : List UInt8) :
    (CatFound.found stdin).byte 1624688 = 99 ∧
    (CatFound.found stdin).byte 1624689 = 97 ∧
    (CatFound.found stdin).byte 1624690 = 116 := by
  let m := CatFound.allocatedName stdin
  have hm : m.size = 1638400 := by
    have sz := CatFound.size stdin
    change (selected m).size = _ at sz
    simp only [selected, withUtility, validated, descriptorAt, withName, withTail,
      Mem.size_write8, Mem.size_write16, Mem.size_write32] at sz
    exact sz
  have h0 : (withName m).byte 1624688 = 99 := by
    exact Mem.byte_writeN_in (withTail m) 1624688 2 24931 0
      (by simp only [withTail, Mem.size_write8, hm]; omega) (by decide)
  have h1 : (withName m).byte 1624689 = 97 := by
    exact Mem.byte_writeN_in (withTail m) 1624688 2 24931 1
      (by simp only [withTail, Mem.size_write8, hm]; omega) (by decide)
  have h2 : (withName m).byte 1624690 = 116 := by
    rw [withName, Mem.byte_write16_of_disjoint (by decide), withTail]
    exact Mem.byte_writeN_in m 1624690 1 116 0 (by rw [hm]; decide) (by decide)
  change (selected m).byte _ = _ ∧ (selected m).byte _ = _ ∧ (selected m).byte _ = _
  simp (disch := decide) only [selected, withUtility, validated, descriptorAt, Nat.reduceAdd,
    Mem.byte_write32_of_disjoint, h0, h1, h2, and_self]
#print axioms nameBytes
end CatFoundName
