/- Read a byte from the first active data segment of the exact decoded
   guest. The second active segment starts strictly above the byte. -/
import CatInitialMachine

open Wasm2Lean
namespace CatImage
set_option maxRecDepth 100000
set_option maxHeartbeats 500000
set_option Elab.async false

private theorem slice (f : Decode.File) (a b k x : Nat) (hi : b ≤ f.len)
    (present : a+k < b) (value : f.slx (a+k) (a+k+1) [] = [x]) :
    (f.slx a b [])[k]? = some x := by
  have first : (f.sl a (a+k) []).length = k := by
    rw [Decode.File.sl_length _ _ _ (by omega) (by omega)]
    omega
  rw [Decode.File.slx_eq _ _ _ _ (by omega) (by omega)] at value
  rw [Decode.File.slx_eq _ _ _ _ (by omega) hi,
    Decode.File.sl_split _ _ (a+k) _ _ (by omega) (by omega),
    Decode.File.sl_split _ (a+k) (a+k+1) _ _ (by omega) (by omega),
    Decode.File.sl_app _ (a+k) (a+k+1), value,
    Decode.File.sl_app _ a (a+k), List.getElem?_append_right (by omega), first,
    Nat.sub_self]
  rfl

private theorem twoSegments {σ : Type} (m : Module) (state : σ) (i j : Instrs)
    (xs ys : List Nat) (k x : Nat)
    (shape : m.datas = [⟨.active 0 i, xs⟩, ⟨.active 0 j, ys⟩])
    (one : dataAddress (initGlobalsOf m) i = 1048576)
    (two : dataAddress (initGlobalsOf m) j = 1623404)
    (pages : m.memLimits.min = 25)
    (before : 1048576 + k < 1623404) (value : xs[k]? = some x) :
    (m.initStore state).mem.byte (1048576 + k) = UInt8.ofNat x := by
  let initial := ByteArray.mk (Array.replicate (m.memLimits.min * Mem.pageSize) (0 : UInt8))
  change (m.datas.foldl (applyInitData (initGlobalsOf m)) initial).get! (1048576+k) = _
  rw [shape]
  change (dataFold (dataFold initial (dataAddress (initGlobalsOf m) i) xs)
    (dataAddress (initGlobalsOf m) j) ys).get! _ = _
  rw [one, two, dataFold_get_before _ _ _ _ before]
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.mp value
  apply dataFold_get_written
  simp only [initial, ByteArray.size, Array.size_replicate, pages, Mem.pageSize]
  omega

theorem byte {σ : Type} (state : σ) (k x : Nat)
    (lo : 1048576 ≤ k) (hi : k < 1623402)
    (v : Coreutils.file.slx (551134 + (k-1048576)) (551134 + (k-1048576)+1) [] = [x]) :
    (Coreutils.module.initStore state).mem.byte k = UInt8.ofNat x := by
  have len : Coreutils.file.len = 1218610 := by kernel_rfl
  have value := slice Coreutils.file 551134 1125960 (k-1048576) x (by omega) (by omega) v
  have h := twoSegments Coreutils.module state (.i32Const 1048576#32 ;; Instrs.nil)
    (.i32Const 1623404#32 ;; Instrs.nil) (Coreutils.file.slx 551134 1125960 [])
    (Coreutils.file.slx 1125969 1126233 []) (k-1048576) x
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) CatInitialMachine.exact_mem_pages
    (by omega) value
  rwa [Nat.add_sub_of_le lo] at h

theorem selector {σ : Type} (state : σ) :
    (Coreutils.module.initStore state).mem.read32 1059256 = 96#32 := by
  have a := byte state 1059256 96 (by decide) (by decide) (by kernel_rfl)
  have b := byte state 1059257 0 (by decide) (by decide) (by kernel_rfl)
  have c := byte state 1059258 0 (by decide) (by decide) (by kernel_rfl)
  have d := byte state 1059259 0 (by decide) (by decide) (by kernel_rfl)
  unfold Mem.byte at a b c d
  simp only [Mem.read32, Mem.readN, Mem.readLE, Nat.reduceAdd, a, b, c, d]
  rfl

theorem literal {σ : Type} (state : σ) :
    (Coreutils.module.initStore state).mem.read16 1111441 = 24931#16 ∧
    (Coreutils.module.initStore state).mem.read8 1111443 = 116#8 := by
  have c := byte state 1111441 99 (by decide) (by decide) (by kernel_rfl)
  have a := byte state 1111442 97 (by decide) (by decide) (by kernel_rfl)
  have t := byte state 1111443 116 (by decide) (by decide) (by kernel_rfl)
  unfold Mem.byte at c a t
  simp only [Mem.read16, Mem.read8, Mem.readN, Mem.readLE, Nat.reduceAdd, c, a, t]
  exact ⟨rfl, rfl⟩

#print axioms selector
#print axioms literal

theorem secondByte {σ : Type} (state : σ) (k x : Nat)
    (lo : 1623404 ≤ k) (hi : k < 1623668)
    (v : Coreutils.file.slx (1125969 + (k-1623404)) (1125969 + (k-1623404)+1) [] = [x]) :
    (Coreutils.module.initStore state).mem.byte k = UInt8.ofNat x := by
  have len : Coreutils.file.len = 1218610 := by kernel_rfl
  have value := slice Coreutils.file 1125969 1126233 (k-1623404) x (by omega) (by omega) v
  obtain ⟨lt, eq⟩ := List.getElem?_eq_some_iff.mp value
  let p1 : Instrs := .i32Const 1048576#32 ;; Instrs.nil
  let p2 : Instrs := .i32Const 1623404#32 ;; Instrs.nil
  let xs := Coreutils.file.slx 551134 1125960 []
  let ys := Coreutils.file.slx 1125969 1126233 []
  have bound : 1623404 + (k-1623404) < Coreutils.module.memLimits.min * Mem.pageSize := by
    rw [CatInitialMachine.exact_mem_pages, Mem.pageSize]; omega
  have h := init_memory_last_segment_byte Coreutils.module state
    [⟨.active 0 p1, xs⟩] ⟨.active 0 p2, ys⟩ 0 p2 1623404 (k-1623404)
    (by kernel_rfl) rfl (by kernel_rfl) lt bound
  have result := h.trans (congrArg UInt8.ofNat eq)
  rw [Nat.add_sub_of_le lo] at result
  exact result

theorem localeSentinel {σ : Type} (state : σ) :
    (Coreutils.module.initStore state).mem.read32 1623652 = 4294967295#32 := by
  have a := secondByte state 1623652 255 (by decide) (by decide) (by kernel_rfl)
  have b := secondByte state 1623653 255 (by decide) (by decide) (by kernel_rfl)
  have c := secondByte state 1623654 255 (by decide) (by decide) (by kernel_rfl)
  have d := secondByte state 1623655 255 (by decide) (by decide) (by kernel_rfl)
  unfold Mem.byte at a b c d
  simp only [Mem.read32, Mem.readN, Mem.readLE, Nat.reduceAdd, a, b, c, d]
  rfl

theorem localeRecord {σ : Type} (state : σ) :
    (Coreutils.module.initStore state).mem.read64 1112472 = 4777962138238978#64 := by
  have a := byte state 1112472 2 (by decide) (by decide) (by kernel_rfl)
  have b := byte state 1112473 0 (by decide) (by decide) (by kernel_rfl)
  have c := byte state 1112474 0 (by decide) (by decide) (by kernel_rfl)
  have d := byte state 1112475 0 (by decide) (by decide) (by kernel_rfl)
  have e := byte state 1112476 136 (by decide) (by decide) (by kernel_rfl)
  have f := byte state 1112477 249 (by decide) (by decide) (by kernel_rfl)
  have g := byte state 1112478 16 (by decide) (by decide) (by kernel_rfl)
  have h := byte state 1112479 0 (by decide) (by decide) (by kernel_rfl)
  unfold Mem.byte at a b c d e f g h
  simp only [Mem.read64, Mem.readN, Mem.readLE, Nat.reduceAdd, a, b, c, d, e, f, g, h]
  rfl
#print axioms localeSentinel
#print axioms localeRecord
end CatImage
