/- Combine proved f660 output and preserved entry bytes into the
   301-byte caller model. Neither component is implicitly discharged. -/
import CatLocale660Seed
import CatLocaleTailMemory
import CatGrowingTrace
open Wasm2Lean CatByteTrace
namespace CatLocaleTailSeed
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option Elab.async false
def known : Snapshot := [(1047928,9,0xff0000000000006e65), (1047940,8,0x5355), (1048192,16,0x4000000010018cb6000000001), (1048208,16,0x6e650000000200194c60), (1048224,16,0xffd780000000000005355000000ff), (1048240,16,0x0), (1048256,16,0x170000007f00195d6000000000), (1048272,16,0x59), (1624160,4,0x14), (1624168,4,0x10), (1624180,8,0x19742800195068), (1624224,4,0x18ca78), (1624688,3,0x746163), (1624704,4,0x18c898), (1624716,4,0x12), (1624924,4,0x23), (1659004,4,0x32)]
def residual : Snapshot := [(1047800,16,0x7c00000007000000030018ca70), (1047816,4,0x18cae0), (1047856,9,0xff0000000000006e65), (1047868,8,0x5355), (1048288,16,0x30018ca600000000900000003), (1048304,16,0x0), (1048320,16,0x30018ca600000000900000000), (1048336,16,0x0), (1048352,16,0x1000000030018ca6000000000), (1048368,12,0x18caa00000000400000000), (1623456,8,0xffffffff00000000), (1623652,4,0xffffffff), (1623952,4,0x0), (1624796,4,0x83)]

theorem get_append (xs ys : Snapshot) (j : Nat) :
    Snapshot.get (xs ++ ys) j = (xs.get j).orElse (fun _ => ys.get j) := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    rcases p with ⟨a,n,v⟩
    simp only [List.cons_append, Snapshot.get, put]
    split
    · rfl
    · exact ih
theorem appendModels (m : Mem) (xs ys : Snapshot) (hx : Models m xs.get) (hy : Models m ys.get) :
    Models m (Snapshot.get (xs ++ ys)) := by
  intro j v e
  rw [get_append] at e
  cases h : xs.get j with
  | none => exact hy j v (by simpa [h] using e)
  | some x => exact hx j v (by simpa [h] using e)
theorem assemble (m : Mem) (hk : Models m known.get) (hr : Models m residual.get) :
    Models m CatLocaleTailMemory.seed.get := by
  have h := appendModels m known residual hk hr
  unfold CatLocaleTailMemory.seed
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1047800 16 0x7c00000007000000030018ca70 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1047816 4 0x18cae0 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1047856 9 0xff0000000000006e65 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1047868 8 0x5355 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1047928 9 0xff0000000000006e65 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1047940 8 0x5355 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1048192 16 0x4000000010018cb6000000001 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1048208 16 0x6e650000000200194c60 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1048224 16 0xffd780000000000005355000000ff (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1048240 16 0x0 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1048256 16 0x170000007f00195d6000000000 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1048272 16 0x59 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1048288 16 0x30018ca600000000900000003 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1048304 16 0x0 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1048320 16 0x30018ca600000000900000000 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1048336 16 0x0 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1048352 16 0x1000000030018ca6000000000 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1048368 12 0x18caa00000000400000000 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1623456 8 0xffffffff00000000 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1623652 4 0xffffffff (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1623952 4 0x0 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1624160 4 0x14 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1624168 4 0x10 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1624180 8 0x19742800195068 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1624224 4 0x18ca78 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1624688 3 0x746163 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1624704 4 0x18c898 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1624716 4 0x12 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1624796 4 0x83 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1624924 4 0x23 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1659004 4 0x32 (by kernel_rfl)
  intro j v e
  contradiction
/-- A finite model projection, independently checked byte-for-byte. -/
def projected (source : Model) (xs : Snapshot) : Bool :=
  xs.all (fun (a,n,v) => (List.range n).all
    (fun i => source (a+i) == some (v / 256^i % 256)))

theorem project (m : Mem) (source : Model) (xs : Snapshot)
    (h : Models m source) (ok : projected source xs = true) : Models m xs.get := by
  induction xs with
  | nil =>
    intro a v impossible
    contradiction
  | cons p xs ih =>
    rcases p with ⟨a,n,v⟩
    simp only [projected, List.all_cons, Bool.and_eq_true] at ok
    exact CatLocale660Seed.consModel m a n v xs
      (CatLocale660Seed.modelRange h a n v ok.1) (ih ok.2)

theorem preserve (p : CatGrowingTrace.Path) (m : Mem) (xs : Snapshot)
    (h : Models m xs.get)
    (away : ∀ a v, xs.get a = some v → p.untouched a) : Models (p.effect m) xs.get := by
  intro a v e
  rw [p.preserve m a (away a v e)]
  exact h _ _ e

#print axioms project
#print axioms preserve
#print axioms assemble
end CatLocaleTailSeed
