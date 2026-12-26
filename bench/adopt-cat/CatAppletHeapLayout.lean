/- Recover every word in the exact final heap seed from f26 byte readback,
   checked f28 cleanup, and actual caller stores. The six residual words
   must already hold just after f26 and the argument frees. -/
import CatHeap
import CatAppletResidualFrame
open Wasm2Lean CatHeapTrace CatStartupTrace CatAppletParserBridge CatAppletPrefix CatAppletInit
namespace CatAppletHeapLayout
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option Elab.async false
inductive WordTree | nil | node (a v : Nat) (left right : WordTree)
def WordTree.lookup : WordTree → Nat → Option Nat
  | .nil, _ => none
  | .node k v l r, a => bif a == k then some v else bif Nat.ble a k then l.lookup a else r.lookup a
def WordTree.words : WordTree → List (Nat × Nat)
  | .nil => []
  | .node k v l r => l.words ++ [(k,v)] ++ r.words
theorem WordTree.found (t : WordTree) (a v : Nat) (h : t.lookup a = some v) : (a,v) ∈ t.words := by
  induction t with
  | nil => contradiction
  | node k w l r hl hr =>
    simp only [lookup, words] at h ⊢
    by_cases eq : a == k
    · rw [eq, Bool.cond_true, Option.some.injEq] at h
      have he : a = k := beq_iff_eq.mp eq
      subst a
      subst v
      simp
    · have ne : (a == k) = false := Bool.eq_false_iff.mpr eq
      rw [ne, Bool.cond_false] at h
      cases e : Nat.ble a k
      · rw [e, Bool.cond_false] at h
        exact List.mem_append_right _ (hr h)
      · rw [e, Bool.cond_true] at h
        exact List.mem_append_left _ (List.mem_append_left _ (hl h))
def heapTree : WordTree := (.node 1678064 5 (.node 1676444 67 (.node 1670716 35 (.node 1624464 1668136 (.node 1060376 1 (.node 982420 0 (.node 982408 16 (.node 982400 1679296 (.node 982396 16 .nil .nil) .nil) (.node 982416 11 (.node 982412 1679440 .nil .nil) .nil)) (.node 1060364 4 (.node 1060360 12 (.node 1060356 107 .nil .nil) .nil) (.node 1060372 0 .nil .nil))) (.node 1624184 1689128 (.node 1624164 273 (.node 1624160 340 (.node 1060380 1 .nil .nil) .nil) (.node 1624180 0 (.node 1624176 1624656 .nil .nil) .nil)) (.node 1624240 1657976 (.node 1624224 1658984 (.node 1624192 4294967270 .nil .nil) .nil) (.node 1624272 1624792 .nil .nil)))) (.node 1668160 1624464 (.node 1624692 1658984 (.node 1624668 19 (.node 1624496 1670936 (.node 1624480 1669432 .nil .nil) .nil) (.node 1624688 1624216 (.node 1624684 17 .nil .nil) .nil)) (.node 1668152 0 (.node 1668148 1668136 (.node 1668140 257 .nil .nil) .nil) (.node 1668156 0 .nil .nil))) (.node 1669452 0 (.node 1668396 1042 (.node 1668392 256 (.node 1668164 0 .nil .nil) .nil) (.node 1669448 0 (.node 1669444 1669432 .nil .nil) .nil)) (.node 1670696 1264 (.node 1669460 4 (.node 1669456 1624480 .nil .nil) .nil) (.node 1670700 18 .nil .nil))))) (.node 1675964 66 (.node 1670908 35 (.node 1670828 67 (.node 1670768 4 (.node 1670764 67 (.node 1670748 19 .nil .nil) .nil) (.node 1670776 1 (.node 1670772 1676224 .nil .nil) .nil)) (.node 1670840 1 (.node 1670836 1676336 (.node 1670832 4 .nil .nil) .nil) (.node 1670892 19 .nil .nil))) (.node 1670948 1670936 (.node 1670920 1 (.node 1670916 1 (.node 1670912 1 .nil .nil) .nil) (.node 1670940 5025 (.node 1670924 1670896 .nil .nil) .nil)) (.node 1670960 1624496 (.node 1670956 0 (.node 1670952 0 .nil .nil) .nil) (.node 1670964 8 .nil .nil)))) (.node 1676108 115 (.node 1676036 1678128 (.node 1675976 1 (.node 1675972 1676112 (.node 1675968 4 .nil .nil) .nil) (.node 1676032 4 (.node 1676028 67 .nil .nil) .nil)) (.node 1676096 1 (.node 1676092 19 (.node 1676040 1 .nil .nil) .nil) (.node 1676100 1 .nil .nil))) (.node 1676332 67 (.node 1676220 115 (.node 1676116 1060372 (.node 1676112 1676096 .nil .nil) .nil) (.node 1676228 1060356 (.node 1676224 1670912 .nil .nil) .nil)) (.node 1676396 35 (.node 1676340 1670704 (.node 1676336 1 .nil .nil) .nil) (.node 1676428 19 .nil .nil)))))) (.node 1677252 1677440 (.node 1676824 1 (.node 1676588 115 (.node 1676516 1676704 (.node 1676456 1 (.node 1676452 1676592 (.node 1676448 4 .nil .nil) .nil) (.node 1676512 4 (.node 1676508 67 .nil .nil) .nil)) (.node 1676576 1 (.node 1676572 19 (.node 1676520 1 .nil .nil) .nil) (.node 1676580 1 .nil .nil))) (.node 1676764 35 (.node 1676700 67 (.node 1676596 1060372 (.node 1676592 1676576 .nil .nil) .nil) (.node 1676708 1676432 (.node 1676704 5 .nil .nil) .nil)) (.node 1676816 4 (.node 1676812 67 (.node 1676796 19 .nil .nil) .nil) (.node 1676820 1676960 .nil .nil)))) (.node 1677068 67 (.node 1676944 1 (.node 1676884 1677072 (.node 1676880 4 (.node 1676876 67 .nil .nil) .nil) (.node 1676940 19 (.node 1676888 1 .nil .nil) .nil)) (.node 1676960 1676944 (.node 1676956 115 (.node 1676948 1 .nil .nil) .nil) (.node 1676964 1060372 .nil .nil))) (.node 1677184 4 (.node 1677132 35 (.node 1677076 1676800 (.node 1677072 5 .nil .nil) .nil) (.node 1677180 67 (.node 1677164 19 .nil .nil) .nil)) (.node 1677244 67 (.node 1677192 1 (.node 1677188 1677328 .nil .nil) .nil) (.node 1677248 4 .nil .nil))))) (.node 1677680 1 (.node 1677500 35 (.node 1677328 1677312 (.node 1677312 1 (.node 1677308 19 (.node 1677256 1 .nil .nil) .nil) (.node 1677324 115 (.node 1677316 1 .nil .nil) .nil)) (.node 1677440 5 (.node 1677436 67 (.node 1677332 1060372 .nil .nil) .nil) (.node 1677444 1677168 .nil .nil))) (.node 1677612 67 (.node 1677552 4 (.node 1677548 67 (.node 1677532 19 .nil .nil) .nil) (.node 1677560 1 (.node 1677556 1677696 .nil .nil) .nil)) (.node 1677624 1 (.node 1677620 1677808 (.node 1677616 4 .nil .nil) .nil) (.node 1677676 19 .nil .nil)))) (.node 1677920 4 (.node 1677808 5 (.node 1677696 1677680 (.node 1677692 115 (.node 1677684 1 .nil .nil) .nil) (.node 1677804 67 (.node 1677700 1060372 .nil .nil) .nil)) (.node 1677900 19 (.node 1677868 35 (.node 1677812 1679280 .nil .nil) .nil) (.node 1677916 67 .nil .nil))) (.node 1677992 1 (.node 1677980 67 (.node 1677928 1 (.node 1677924 1680416 .nil .nil) .nil) (.node 1677988 1678064 (.node 1677984 4 .nil .nil) .nil)) (.node 1678052 1 (.node 1678048 1 (.node 1678044 19 .nil .nil) .nil) (.node 1678060 67 .nil .nil))))))) (.node 1679640 4 (.node 1678928 4 (.node 1678508 35 (.node 1678260 1678448 (.node 1678192 4 (.node 1678128 5 (.node 1678124 67 (.node 1678068 1677904 .nil .nil) .nil) (.node 1678188 67 (.node 1678132 1677536 .nil .nil) .nil)) (.node 1678252 67 (.node 1678200 1 (.node 1678196 1678336 .nil .nil) .nil) (.node 1678256 4 .nil .nil))) (.node 1678336 1678320 (.node 1678320 1 (.node 1678316 19 (.node 1678264 1 .nil .nil) .nil) (.node 1678332 115 (.node 1678324 1 .nil .nil) .nil)) (.node 1678448 5 (.node 1678444 67 (.node 1678340 1060372 .nil .nil) .nil) (.node 1678452 1670752 .nil .nil)))) (.node 1678688 1 (.node 1678620 67 (.node 1678560 4 (.node 1678556 67 (.node 1678540 19 .nil .nil) .nil) (.node 1678568 1 (.node 1678564 1678704 .nil .nil) .nil)) (.node 1678632 1 (.node 1678628 1678816 (.node 1678624 4 .nil .nil) .nil) (.node 1678684 19 .nil .nil))) (.node 1678816 5 (.node 1678704 1678688 (.node 1678700 115 (.node 1678692 1 .nil .nil) .nil) (.node 1678812 67 (.node 1678708 1060372 .nil .nil) .nil)) (.node 1678908 19 (.node 1678876 35 (.node 1678820 1678544 .nil .nil) .nil) (.node 1678924 67 .nil .nil))))) (.node 1679472 4 (.node 1679072 1679056 (.node 1679000 1 (.node 1678988 67 (.node 1678936 1 (.node 1678932 1679072 .nil .nil) .nil) (.node 1678996 1679184 (.node 1678992 4 .nil .nil) .nil)) (.node 1679060 1 (.node 1679056 1 (.node 1679052 19 .nil .nil) .nil) (.node 1679068 115 .nil .nil))) (.node 1679276 19 (.node 1679184 5 (.node 1679180 67 (.node 1679076 1060372 .nil .nil) .nil) (.node 1679244 35 (.node 1679188 1678912 .nil .nil) .nil)) (.node 1679460 4 (.node 1679436 979 (.node 1679292 147 .nil .nil) .nil) (.node 1679464 1676400 .nil .nil)))) (.node 1679544 4 (.node 1679520 4 (.node 1679484 4 (.node 1679480 1 (.node 1679476 1670768 .nil .nil) .nil) (.node 1679492 1 (.node 1679488 1670832 .nil .nil) .nil)) (.node 1679536 1676448 (.node 1679532 4 (.node 1679524 1676768 .nil .nil) .nil) (.node 1679540 1 .nil .nil))) (.node 1679596 1676816 (.node 1679580 4 (.node 1679552 1 (.node 1679548 1676512 .nil .nil) .nil) (.node 1679592 4 (.node 1679584 1677136 .nil .nil) .nil)) (.node 1679608 1676880 (.node 1679604 4 (.node 1679600 1 .nil .nil) .nil) (.node 1679612 1 .nil .nil)))))) (.node 1679960 1 (.node 1679788 1678256 (.node 1679716 1675968 (.node 1679668 1677248 (.node 1679656 1677184 (.node 1679652 4 (.node 1679644 1677504 .nil .nil) .nil) (.node 1679664 4 (.node 1679660 1 .nil .nil) .nil)) (.node 1679704 1670720 (.node 1679700 4 (.node 1679672 1 .nil .nil) .nil) (.node 1679712 4 .nil .nil))) (.node 1679764 1678512 (.node 1679728 1676032 (.node 1679724 4 (.node 1679720 1 .nil .nil) .nil) (.node 1679760 4 (.node 1679732 1 .nil .nil) .nil)) (.node 1679780 1 (.node 1679776 1678192 (.node 1679772 4 .nil .nil) .nil) (.node 1679784 4 .nil .nil)))) (.node 1679884 1679248 (.node 1679840 1 (.node 1679824 1678880 (.node 1679820 4 (.node 1679792 1 .nil .nil) .nil) (.node 1679836 1678560 (.node 1679832 4 .nil .nil) .nil)) (.node 1679852 1 (.node 1679848 1678624 (.node 1679844 4 .nil .nil) .nil) (.node 1679880 4 .nil .nil))) (.node 1679912 1 (.node 1679900 1 (.node 1679896 1678928 (.node 1679892 4 .nil .nil) .nil) (.node 1679908 1678992 (.node 1679904 4 .nil .nil) .nil)) (.node 1679952 4 (.node 1679944 1677872 (.node 1679940 4 .nil .nil) .nil) (.node 1679956 1677552 .nil .nil))))) (.node 1680420 1060372 (.node 1680032 1 (.node 1680012 4 (.node 1679972 1 (.node 1679968 1677616 (.node 1679964 4 .nil .nil) .nil) (.node 1680004 1680528 (.node 1680000 4 .nil .nil) .nil)) (.node 1680024 4 (.node 1680020 1 (.node 1680016 1677920 .nil .nil) .nil) (.node 1680028 1677984 .nil .nil))) (.node 1680084 4 (.node 1680072 4 (.node 1680064 1680896 (.node 1680060 4 .nil .nil) .nil) (.node 1680080 1 (.node 1680076 1680576 .nil .nil) .nil)) (.node 1680412 115 (.node 1680092 1 (.node 1680088 1680640 .nil .nil) .nil) (.node 1680416 1678048 .nil .nil)))) (.node 1680700 19 (.node 1680584 1 (.node 1680572 67 (.node 1680556 19 (.node 1680524 35 .nil .nil) .nil) (.node 1680580 1680720 (.node 1680576 4 .nil .nil) .nil)) (.node 1680644 1680832 (.node 1680640 4 (.node 1680636 67 .nil .nil) .nil) (.node 1680648 1 .nil .nil))) (.node 1680828 67 (.node 1680716 115 (.node 1680708 1 (.node 1680704 1 .nil .nil) .nil) (.node 1680724 1060372 (.node 1680720 1680704 .nil .nil) .nil)) (.node 1680892 35 (.node 1680836 1680560 (.node 1680832 5 .nil .nil) .nil) (.node 1680924 8211 .nil .nil))))))))
theorem seedMem (a v : Nat) (h : CatHeapData.seed a = some v) : (a,v) ∈ heapTree.words := by
  change (if (982368 ≤ a ∧ a+4 ≤ 982528) ∨ (1048224 ≤ a ∧ a+4 ≤ 1623772) ∨ 1624160 ≤ a
    then heapTree.lookup a else none) = some v at h
  split at h
  · exact heapTree.found a v h
  · contradiction

def residual : Snapshot := [(1060356,107), (1060360,12), (1060364,4), (1060372,0), (1060376,1), (1624668,19)]

private def extensionOK (p : Nat × Nat) : Bool :=
  decide (p.1 % 4 = 0 ∧ p.1 + 4 ≤ 1703936) &&
    (if residual.get p.1 = some p.2 then true
     else CatByteTrace.readLE CatAppletParseReadback.bytesAfter p.1 4 == some p.2)
private def extChunk0 : Snapshot := [(1060356,107), (1060360,12), (1060364,4), (1060372,0), (1060376,1), (1624668,19), (1624684,17), (1670700,18)]
private theorem extChunkOK0 : extChunk0.all extensionOK = true := by kernel_rfl
private def extChunk1 : Snapshot := [(1670716,35), (1670748,19), (1670764,67), (1670768,4), (1670828,67), (1670832,4), (1670836,1676336), (1670840,1)]
private theorem extChunkOK1 : extChunk1.all extensionOK = true := by kernel_rfl
private def extChunk2 : Snapshot := [(1670892,19), (1670908,35), (1670912,1), (1670916,1), (1670920,1), (1675968,4), (1676028,67), (1676032,4)]
private theorem extChunkOK2 : extChunk2.all extensionOK = true := by kernel_rfl
private def extChunk3 : Snapshot := [(1676036,1678128), (1676040,1), (1676092,19), (1676096,1), (1676100,1), (1676108,115), (1676220,115), (1676332,67)]
private theorem extChunkOK3 : extChunk3.all extensionOK = true := by kernel_rfl
private def extChunk4 : Snapshot := [(1676336,1), (1676340,1670704), (1676396,35), (1676428,19), (1676444,67), (1676448,4), (1676508,67), (1676512,4)]
private theorem extChunkOK4 : extChunk4.all extensionOK = true := by kernel_rfl
private def extChunk5 : Snapshot := [(1676516,1676704), (1676520,1), (1676572,19), (1676576,1), (1676580,1), (1676588,115), (1676700,67), (1676704,5)]
private theorem extChunkOK5 : extChunk5.all extensionOK = true := by kernel_rfl
private def extChunk6 : Snapshot := [(1676708,1676432), (1676764,35), (1676796,19), (1676812,67), (1676816,4), (1676876,67), (1676880,4), (1676884,1677072)]
private theorem extChunkOK6 : extChunk6.all extensionOK = true := by kernel_rfl
private def extChunk7 : Snapshot := [(1676888,1), (1676940,19), (1676944,1), (1676948,1), (1676956,115), (1677068,67), (1677072,5), (1677076,1676800)]
private theorem extChunkOK7 : extChunk7.all extensionOK = true := by kernel_rfl
private def extChunk8 : Snapshot := [(1677132,35), (1677164,19), (1677180,67), (1677184,4), (1677244,67), (1677248,4), (1677252,1677440), (1677256,1)]
private theorem extChunkOK8 : extChunk8.all extensionOK = true := by kernel_rfl
private def extChunk9 : Snapshot := [(1677308,19), (1677312,1), (1677316,1), (1677324,115), (1677436,67), (1677440,5), (1677444,1677168), (1677500,35)]
private theorem extChunkOK9 : extChunk9.all extensionOK = true := by kernel_rfl
private def extChunk10 : Snapshot := [(1677532,19), (1677548,67), (1677552,4), (1677612,67), (1677616,4), (1677620,1677808), (1677624,1), (1677676,19)]
private theorem extChunkOK10 : extChunk10.all extensionOK = true := by kernel_rfl
private def extChunk11 : Snapshot := [(1677680,1), (1677684,1), (1677692,115), (1677804,67), (1677808,5), (1677812,1679280), (1677868,35), (1677900,19)]
private theorem extChunkOK11 : extChunk11.all extensionOK = true := by kernel_rfl
private def extChunk12 : Snapshot := [(1677916,67), (1677920,4), (1677980,67), (1677984,4), (1677988,1678064), (1677992,1), (1678044,19), (1678048,1)]
private theorem extChunkOK12 : extChunk12.all extensionOK = true := by kernel_rfl
private def extChunk13 : Snapshot := [(1678052,1), (1678060,67), (1678064,5), (1678068,1677904), (1678124,67), (1678128,5), (1678132,1677536), (1678188,67)]
private theorem extChunkOK13 : extChunk13.all extensionOK = true := by kernel_rfl
private def extChunk14 : Snapshot := [(1678192,4), (1678252,67), (1678256,4), (1678260,1678448), (1678264,1), (1678316,19), (1678320,1), (1678324,1)]
private theorem extChunkOK14 : extChunk14.all extensionOK = true := by kernel_rfl
private def extChunk15 : Snapshot := [(1678332,115), (1678444,67), (1678448,5), (1678452,1670752), (1678508,35), (1678540,19), (1678556,67), (1678560,4)]
private theorem extChunkOK15 : extChunk15.all extensionOK = true := by kernel_rfl
private def extChunk16 : Snapshot := [(1678620,67), (1678624,4), (1678628,1678816), (1678632,1), (1678684,19), (1678688,1), (1678692,1), (1678700,115)]
private theorem extChunkOK16 : extChunk16.all extensionOK = true := by kernel_rfl
private def extChunk17 : Snapshot := [(1678812,67), (1678816,5), (1678820,1678544), (1678876,35), (1678908,19), (1678924,67), (1678928,4), (1678988,67)]
private theorem extChunkOK17 : extChunk17.all extensionOK = true := by kernel_rfl
private def extChunk18 : Snapshot := [(1678992,4), (1678996,1679184), (1679000,1), (1679052,19), (1679056,1), (1679060,1), (1679068,115), (1679180,67)]
private theorem extChunkOK18 : extChunk18.all extensionOK = true := by kernel_rfl
private def extChunk19 : Snapshot := [(1679184,5), (1679188,1678912), (1679244,35), (1679276,19), (1679292,147), (1679436,979), (1679460,4), (1679464,1676400)]
private theorem extChunkOK19 : extChunk19.all extensionOK = true := by kernel_rfl
private def extChunk20 : Snapshot := [(1679472,4), (1679484,4), (1679488,1670832), (1679492,1), (1679520,4), (1679524,1676768), (1679532,4), (1679544,4)]
private theorem extChunkOK20 : extChunk20.all extensionOK = true := by kernel_rfl
private def extChunk21 : Snapshot := [(1679548,1676512), (1679552,1), (1679580,4), (1679584,1677136), (1679592,4), (1679604,4), (1679608,1676880), (1679612,1)]
private theorem extChunkOK21 : extChunk21.all extensionOK = true := by kernel_rfl
private def extChunk22 : Snapshot := [(1679640,4), (1679644,1677504), (1679652,4), (1679664,4), (1679668,1677248), (1679672,1), (1679700,4), (1679704,1670720)]
private theorem extChunkOK22 : extChunk22.all extensionOK = true := by kernel_rfl
private def extChunk23 : Snapshot := [(1679712,4), (1679724,4), (1679728,1676032), (1679732,1), (1679760,4), (1679764,1678512), (1679772,4), (1679784,4)]
private theorem extChunkOK23 : extChunk23.all extensionOK = true := by kernel_rfl
private def extChunk24 : Snapshot := [(1679788,1678256), (1679792,1), (1679820,4), (1679824,1678880), (1679832,4), (1679844,4), (1679848,1678624), (1679852,1)]
private theorem extChunkOK24 : extChunk24.all extensionOK = true := by kernel_rfl
private def extChunk25 : Snapshot := [(1679880,4), (1679884,1679248), (1679892,4), (1679904,4), (1679908,1678992), (1679912,1), (1679940,4), (1679944,1677872)]
private theorem extChunkOK25 : extChunk25.all extensionOK = true := by kernel_rfl
private def extChunk26 : Snapshot := [(1679952,4), (1679964,4), (1679968,1677616), (1679972,1), (1680000,4), (1680004,1680528), (1680012,4), (1680024,4)]
private theorem extChunkOK26 : extChunk26.all extensionOK = true := by kernel_rfl
private def extChunk27 : Snapshot := [(1680028,1677984), (1680032,1), (1680060,4), (1680064,1680896), (1680072,4), (1680076,1680576), (1680080,1), (1680084,4)]
private theorem extChunkOK27 : extChunk27.all extensionOK = true := by kernel_rfl
private def extChunk28 : Snapshot := [(1680088,1680640), (1680092,1), (1680412,115), (1680524,35), (1680556,19), (1680572,67), (1680576,4), (1680580,1680720)]
private theorem extChunkOK28 : extChunk28.all extensionOK = true := by kernel_rfl
private def extChunk29 : Snapshot := [(1680584,1), (1680636,67), (1680640,4), (1680644,1680832), (1680648,1), (1680700,19), (1680704,1), (1680708,1)]
private theorem extChunkOK29 : extChunk29.all extensionOK = true := by kernel_rfl
private def extChunk30 : Snapshot := [(1680716,115), (1680720,1680704), (1680724,1060372), (1680828,67), (1680832,5), (1680836,1680560), (1680892,35)]
private theorem extChunkOK30 : extChunk30.all extensionOK = true := by kernel_rfl

def extension : Snapshot := extChunk0 ++ extChunk1 ++ extChunk2 ++ extChunk3 ++ extChunk4 ++ extChunk5 ++ extChunk6 ++ extChunk7 ++ extChunk8 ++ extChunk9 ++ extChunk10 ++ extChunk11 ++ extChunk12 ++ extChunk13 ++ extChunk14 ++ extChunk15 ++ extChunk16 ++ extChunk17 ++ extChunk18 ++ extChunk19 ++ extChunk20 ++ extChunk21 ++ extChunk22 ++ extChunk23 ++ extChunk24 ++ extChunk25 ++ extChunk26 ++ extChunk27 ++ extChunk28 ++ extChunk29 ++ extChunk30
private theorem extensionChecked : extension.all extensionOK = true := by
  simp only [extension, List.all_append, extChunkOK0, extChunkOK1, extChunkOK2, extChunkOK3, extChunkOK4, extChunkOK5, extChunkOK6, extChunkOK7, extChunkOK8, extChunkOK9, extChunkOK10, extChunkOK11, extChunkOK12, extChunkOK13, extChunkOK14, extChunkOK15, extChunkOK16, extChunkOK17, extChunkOK18, extChunkOK19, extChunkOK20, extChunkOK21, extChunkOK22, extChunkOK23, extChunkOK24, extChunkOK25, extChunkOK26, extChunkOK27, extChunkOK28, extChunkOK29, extChunkOK30, Bool.and_self]
theorem extensionModels (c : Mem) (h : Seed c) (hr : Trace.Models (released c) residual.get) :
    Trace.Models (released c) extension.get := by
  have fit : 1703936 ≤ (released c).size := by
    change 1703936 ≤ (CatAppletParseReadback.after (parsed c)).size
    rw [CatAppletParseReadback.sizeAfter]
    exact parsedFits c h
  have hb := CatAppletParseReadback.bytes _ (parsedFits c h) (parsedModel c h)
  apply CatAppletObservation.modelsOfWords _ _ (by omega)
  intro a v hv
  have ok := List.all_eq_true.mp extensionChecked (a,v) hv
  simp only [extensionOK, Bool.and_eq_true, decide_eq_true_eq] at ok
  by_cases e : residual.get a = some v
  · exact hr.load a v ok.1.1 e
  · rw [if_neg e, beq_iff_eq] at ok
    exact CatByteTrace.Width.read_ok .b32 _ a v (by change a+4 ≤ (released c).size; omega)
      (CatByteTrace.readLE_ok hb a 4 v ok.2)
def combined : Snapshot := CatDropMatchesData.finalSnapshot ++ (CatAppletPostMatches.extra ++ extension)
theorem extendedModel (c : Mem) (h : Seed c) (hr : Trace.Models (released c) residual.get) :
    Trace.Models (matched c) combined.get :=
  CatAppletObservation.extOutput CatDropMatchesData.t0 (released c) CatDropMatchesData.snapshot0
    (CatAppletPostMatches.extra ++ extension) CatDropMatchesData.finalSnapshot (cleanupSeed c h)
    (CatAppletObservation.appendModels (cleanupExtra c h).words (extensionModels c h hr))
    CatDropMatchesData.verified

open Wasi
def region (i : Nat) : Prop :=
  (982396 ≤ i ∧ i < 982424) ∨ (1048576 ≤ i ∧ i < 1623772) ∨ 1624160 ≤ i

def pre (m : Mem) := preheader (initialized (bufferAfter m) 1680928#32)

private theorem apart8 (m : Mem) (a : Nat) (v : BitVec 8) (i : Nat)
    (h : region i) (away : a+1 ≤ 982396 ∨ 982424 ≤ a ∧ a+1 ≤ 1048576 ∨ 1623772 ≤ a ∧ a+1 ≤ 1624160) :
    (m.write8 a v).byte i = m.byte i := by
  unfold region at h
  exact Mem.byte_write8_of_disjoint (by omega)
private theorem apart16 (m : Mem) (a : Nat) (v : BitVec 16) (i : Nat)
    (h : region i) (away : a+2 ≤ 982396 ∨ 982424 ≤ a ∧ a+2 ≤ 1048576 ∨ 1623772 ≤ a ∧ a+2 ≤ 1624160) :
    (m.write16 a v).byte i = m.byte i := by
  unfold region at h
  exact Mem.byte_write16_of_disjoint (by omega)
private theorem apart32 (m : Mem) (a : Nat) (v : BitVec 32) (i : Nat)
    (h : region i) (away : a+4 ≤ 982396 ∨ 982424 ≤ a ∧ a+4 ≤ 1048576 ∨ 1623772 ≤ a ∧ a+4 ≤ 1624160) :
    (m.write32 a v).byte i = m.byte i := by
  unfold region at h
  exact Mem.byte_write32_of_disjoint (by omega)
private theorem apart64 (m : Mem) (a : Nat) (v : BitVec 64) (i : Nat)
    (h : region i) (away : a+8 ≤ 982396 ∨ 982424 ≤ a ∧ a+8 ≤ 1048576 ∨ 1623772 ≤ a ∧ a+8 ≤ 1624160) :
    (m.write64 a v).byte i = m.byte i := by
  unfold region at h
  exact Mem.byte_write64_of_disjoint (by omega)
private theorem apartBytes (m : Mem) (a : Nat) (v : List UInt8) (i : Nat)
    (h : region i) (away : a+v.length ≤ 982396 ∨ 982424 ≤ a ∧ a+v.length ≤ 1048576 ∨ 1623772 ≤ a ∧ a+v.length ≤ 1624160) :
    (writeBytes m a v).byte i = m.byte i := by
  unfold region at h
  exact byte_writeBytes _ _ _ _ (by omega)

private theorem frame8 (m : Mem) (a : Nat) (v : BitVec 8)
    (h : a+1 ≤ 982396 ∨ 982424 ≤ a ∧ a+1 ≤ 1048576 ∨ 1623772 ≤ a ∧ a+1 ≤ 1624160) :
    Mem.EqOn region m (m.write8 a v) :=
  ⟨Mem.size_write8 _ _ _, Mem.maxPages_write8 _ _ _, fun i hi => apart8 _ _ _ _ hi h⟩
private theorem frame16 (m : Mem) (a : Nat) (v : BitVec 16)
    (h : a+2 ≤ 982396 ∨ 982424 ≤ a ∧ a+2 ≤ 1048576 ∨ 1623772 ≤ a ∧ a+2 ≤ 1624160) :
    Mem.EqOn region m (m.write16 a v) :=
  ⟨Mem.size_write16 _ _ _, Mem.maxPages_write16 _ _ _, fun i hi => apart16 _ _ _ _ hi h⟩
private theorem frame32 (m : Mem) (a : Nat) (v : BitVec 32)
    (h : a+4 ≤ 982396 ∨ 982424 ≤ a ∧ a+4 ≤ 1048576 ∨ 1623772 ≤ a ∧ a+4 ≤ 1624160) :
    Mem.EqOn region m (m.write32 a v) :=
  ⟨Mem.size_write32 _ _ _, Mem.maxPages_write32 _ _ _, fun i hi => apart32 _ _ _ _ hi h⟩
private theorem frame64 (m : Mem) (a : Nat) (v : BitVec 64)
    (h : a+8 ≤ 982396 ∨ 982424 ≤ a ∧ a+8 ≤ 1048576 ∨ 1623772 ≤ a ∧ a+8 ≤ 1624160) :
    Mem.EqOn region m (m.write64 a v) :=
  ⟨Mem.size_write64 _ _ _, Mem.maxPages_write64 _ _ _, fun i hi => apart64 _ _ _ _ hi h⟩
private theorem frameBytes (m : Mem) (a : Nat) (v : List UInt8)
    (h : a+v.length ≤ 982396 ∨ 982424 ≤ a ∧ a+v.length ≤ 1048576 ∨ 1623772 ≤ a ∧ a+v.length ≤ 1624160) :
    Mem.EqOn region m (writeBytes m a v) :=
  ⟨size_writeBytes _ _ _, maxPages_writeBytes _ _ _, fun i hi => apartBytes _ _ _ _ hi h⟩
private theorem frameFlag (m : Mem) (name len : BitVec 32) :
    Mem.EqOn region m (CatAppletFlags.checked m name len) :=
  ((CatAppletFlags.enter m name len).trans (CatAppletFlags.leave (CatAppletFlags.staged m name len))).mono
    (by intro i hi; unfold region at hi; omega)

private theorem checksFrame (m : Mem) : Mem.EqOn region m (after13 m) := by
  have h1 := frameFlag m 1111769#32 15#32
  have h2 := frameFlag (after1 m) 1111806#32 6#32
  have h3 := frameFlag (after2 m) 1111812#32 8#32
  have h4 := frameFlag (after3 m) 1111800#32 1#32
  have h5 := frameFlag (after4 m) 1111801#32 1#32
  have h6 := frameFlag (after5 m) 1111784#32 16#32
  have h7 := frameFlag (after6 m) 1111829#32 9#32
  have h8 := frameFlag (after7 m) 1111812#32 8#32
  have h9 := frameFlag (after8 m) 1111800#32 1#32
  have h10 := frameFlag (after9 m) 1111812#32 8#32
  have h11 := frameFlag (after10 m) 1111838#32 9#32
  have h12 := frameFlag (after11 m) 1111801#32 1#32
  have h13 := frameFlag (after12 m) 1111756#32 13#32
  exact h1.trans (h2.trans (h3.trans (h4.trans (h5.trans (h6.trans (h7.trans (h8.trans (h9.trans (h10.trans (h11.trans (h12.trans (h13))))))))))))

private theorem iterFrame (m : Mem) : Mem.EqOn region m (iterator m) := by
  let m1 := (m.write8 982430 0#8)
  have h1 := frame8 m 982430 0#8 (by decide)
  let m2 := (m1.write8 982428 0#8)
  have h2 := frame8 m1 982428 0#8 (by decide)
  let m3 := (m2.write8 982427 0#8)
  have h3 := frame8 m2 982427 0#8 (by decide)
  let m4 := (m3.write8 982431 0#8)
  have h4 := frame8 m3 982431 0#8 (by decide)
  let m5 := (m4.write8 982429 0#8)
  have h5 := frame8 m4 982429 0#8 (by decide)
  let m6 := (m5.write32 982713 538976288#32)
  have h6 := frame32 m5 982713 538976288#32 (by decide)
  let m7 := (m6.write8 982712 48#8)
  have h7 := frame8 m6 982712 48#8 (by decide)
  let m8 := (m7.write32 982716 154214432#32)
  have h8 := frame32 m7 982716 154214432#32 (by decide)
  let m9 := (m8.write64 982432 3472328296227680304#64)
  have h9 := frame64 m8 982432 3472328296227680304#64 (by decide)
  let m10 := (m9.write64 982440 3472328296227680304#64)
  have h10 := frame64 m9 982440 3472328296227680304#64 (by decide)
  let m11 := (m10.write64 982448 3472328296227680304#64)
  have h11 := frame64 m10 982448 3472328296227680304#64 (by decide)
  let m12 := (m11.write64 982464 128849018905#64)
  have h12 := frame64 m11 982464 128849018905#64 (by decide)
  let m13 := (m12.write32 982472 31#32)
  have h13 := frame32 m12 982472 31#32 (by decide)
  let m14 := (m13.write64 982456 662345942550192176#64)
  have h14 := frame64 m13 982456 662345942550192176#64 (by decide)
  let m15 := (m14.write8 982478 0#8)
  have h15 := frame8 m14 982478 0#8 (by decide)
  let m16 := (m15.write16 982476 1#16)
  have h16 := frame16 m15 982476 1#16 (by decide)
  let m17 := (m16.write32 982492 0#32)
  have h17 := frame32 m16 982492 0#32 (by decide)
  let m18 := (m17.write64 982484 17179869184#64)
  have h18 := frame64 m17 982484 17179869184#64 (by decide)
  exact h1.trans (h2.trans (h3.trans (h4.trans (h5.trans (h6.trans (h7.trans (h8.trans (h9.trans (h10.trans (h11.trans (h12.trans (h13.trans (h14.trans (h15.trans (h16.trans (h17.trans (h18)))))))))))))))))

private theorem typedFrame (m : Mem) : Mem.EqOn region m (typed m) := by
  let m1 := (m.write64 982696 1601765980019928199#64)
  have h1 := frame64 m 982696 1601765980019928199#64 (by decide)
  let m2 := (m1.write64 982688 16768734776706384730#64)
  have h2 := frame64 m1 982688 16768734776706384730#64 (by decide)
  exact h1.trans (h2)

private theorem initFrame (m : Mem) : Mem.EqOn region m (initialized m 1680928#32) := by
  let a := writeBytes m 1623784 (List.replicate 8 0)
  let b := writeBytes a 1623780 (le 4 8192)
  let c := writeBytes b 1623776 (le 4 1680928)
  let d := writeBytes c 1623796 [3]
  let e := writeBytes d 1623772 [0]
  exact (frameBytes m 1623784 (List.replicate 8 0) (by decide)).trans
    ((frameBytes a 1623780 (le 4 8192) (by decide)).trans
    ((frameBytes b 1623776 (le 4 1680928) (by decide)).trans
    ((frameBytes c 1623796 [3] (by decide)).trans
    ((frameBytes d 1623772 [0] (by decide)).trans
    (frameBytes e 1623792 [0] (by decide))))))

private theorem statFrame (m : Mem) : Mem.EqOn region m (preheader m) :=
  (frameBytes m 982344 statBytes (by decide)).trans
    (frameBytes (stat m) 1623988 (le 4 59) (by decide))


def callerWrites : CatByteTrace.Path :=
  .seq (.write .b64 982408 7213139875594256)
   (.seq (.write .b64 982416 11)
   (.seq (.write .b32 982404 11)
   (.seq (.write .b32 982400 1679296)
   (.seq (.write .b32 982396 16)
   (.seq (.write .b32 1689132 14753)
   (.seq (.write .b32 1624184 1689128)
   (.seq (.write .b32 1624172 14752) (.write .b32 1680924 8211))))))))
def newWords : CatByteTrace.Snapshot :=
  [(1680924,4,8211),(1624172,4,14752),(1624184,4,1689128),(1689132,4,14753),
   (982396,4,16),(982400,4,1679296),(982404,4,11),(982416,8,11),(982408,8,7213139875594256)]
private theorem newModel (m : Mem) (fit : 1703936 ≤ m.size) :
    CatByteTrace.Models (callerWrites.effect m) newWords.get :=
  (CatByteTrace.Snapshot.sound callerWrites m 1703936 [] newWords fit
    (by intro a v h; contradiction) (by kernel_rfl)).2

private theorem writeCongr {m n : Mem} (h : Mem.EqOn region m n) (a k v : Nat) :
    Mem.EqOn region (m.writeN a k v) (n.writeN a k v) := by
  refine ⟨by simp only [Mem.size_writeN, h.size], by simp only [Mem.maxPages_writeN, h.maxPages], ?_⟩
  intro j hj
  simp only [Mem.byte_writeN, h.size, h.byte j hj]
private theorem allocCongr {m n : Mem} (h : Mem.EqOn region m n) :
    Mem.EqOn region (CatAppletAlloc.reserveBuffer m) (CatAppletAlloc.reserveBuffer n) :=
  writeCongr (writeCongr (writeCongr (writeCongr h 1689132 4 14753) 1624184 4 1689128) 1624172 4 14752) 1680924 4 8211

theorem callerFrame (m : Mem) :
    Mem.EqOn region (callerWrites.effect m) (CatAppletWriterFrame.pre m) := by
  let a := argMatches m
  let b := after13 a
  let c := iterator b
  let d := typed c
  let e := initializing d
  let f := CatAppletAlloc.reserveBuffer e
  have h : Mem.EqOn region a e :=
    (checksFrame a).trans ((iterFrame b).trans ((typedFrame c).trans (frame8 d 1623796 2#8 (by decide))))
  change Mem.EqOn region (CatAppletAlloc.reserveBuffer a) _
  exact (allocCongr h).trans ((initFrame f).trans (statFrame (initialized f 1680928#32)))

private def wordOK (p : Nat × Nat) : Bool :=
  decide (p.1 % 4 = 0 ∧ p.1+4 ≤ 1703936 ∧
    ((982396 ≤ p.1 ∧ p.1+4 ≤ 982424) ∨ (1048576 ≤ p.1 ∧ p.1+4 ≤ 1623772) ∨ 1624160 ≤ p.1)) &&
    (if CatByteTrace.readLE newWords.get p.1 4 = some p.2 then true
     else CatAppletParseFrame.byteAway callerWrites p.1 (p.1+4) && combined.get p.1 == some p.2)
private def heapChunk0 : Snapshot := [(982396,16), (982400,1679296), (982408,16), (982412,1679440), (982416,11), (982420,0), (1060356,107), (1060360,12), (1060364,4), (1060372,0), (1060376,1), (1060380,1), (1624160,340), (1624164,273), (1624176,1624656), (1624180,0)]
private theorem heapChunkOK0 : heapChunk0.all wordOK = true := by kernel_rfl
private def heapChunk1 : Snapshot := [(1624184,1689128), (1624192,4294967270), (1624224,1658984), (1624240,1657976), (1624272,1624792), (1624464,1668136), (1624480,1669432), (1624496,1670936), (1624668,19), (1624684,17), (1624688,1624216), (1624692,1658984), (1668140,257), (1668148,1668136), (1668152,0), (1668156,0)]
private theorem heapChunkOK1 : heapChunk1.all wordOK = true := by kernel_rfl
private def heapChunk2 : Snapshot := [(1668160,1624464), (1668164,0), (1668392,256), (1668396,1042), (1669444,1669432), (1669448,0), (1669452,0), (1669456,1624480), (1669460,4), (1670696,1264), (1670700,18), (1670716,35), (1670748,19), (1670764,67), (1670768,4), (1670772,1676224)]
private theorem heapChunkOK2 : heapChunk2.all wordOK = true := by kernel_rfl
private def heapChunk3 : Snapshot := [(1670776,1), (1670828,67), (1670832,4), (1670836,1676336), (1670840,1), (1670892,19), (1670908,35), (1670912,1), (1670916,1), (1670920,1), (1670924,1670896), (1670940,5025), (1670948,1670936), (1670952,0), (1670956,0), (1670960,1624496)]
private theorem heapChunkOK3 : heapChunk3.all wordOK = true := by kernel_rfl
private def heapChunk4 : Snapshot := [(1670964,8), (1675964,66), (1675968,4), (1675972,1676112), (1675976,1), (1676028,67), (1676032,4), (1676036,1678128), (1676040,1), (1676092,19), (1676096,1), (1676100,1), (1676108,115), (1676112,1676096), (1676116,1060372), (1676220,115)]
private theorem heapChunkOK4 : heapChunk4.all wordOK = true := by kernel_rfl
private def heapChunk5 : Snapshot := [(1676224,1670912), (1676228,1060356), (1676332,67), (1676336,1), (1676340,1670704), (1676396,35), (1676428,19), (1676444,67), (1676448,4), (1676452,1676592), (1676456,1), (1676508,67), (1676512,4), (1676516,1676704), (1676520,1), (1676572,19)]
private theorem heapChunkOK5 : heapChunk5.all wordOK = true := by kernel_rfl
private def heapChunk6 : Snapshot := [(1676576,1), (1676580,1), (1676588,115), (1676592,1676576), (1676596,1060372), (1676700,67), (1676704,5), (1676708,1676432), (1676764,35), (1676796,19), (1676812,67), (1676816,4), (1676820,1676960), (1676824,1), (1676876,67), (1676880,4)]
private theorem heapChunkOK6 : heapChunk6.all wordOK = true := by kernel_rfl
private def heapChunk7 : Snapshot := [(1676884,1677072), (1676888,1), (1676940,19), (1676944,1), (1676948,1), (1676956,115), (1676960,1676944), (1676964,1060372), (1677068,67), (1677072,5), (1677076,1676800), (1677132,35), (1677164,19), (1677180,67), (1677184,4), (1677188,1677328)]
private theorem heapChunkOK7 : heapChunk7.all wordOK = true := by kernel_rfl
private def heapChunk8 : Snapshot := [(1677192,1), (1677244,67), (1677248,4), (1677252,1677440), (1677256,1), (1677308,19), (1677312,1), (1677316,1), (1677324,115), (1677328,1677312), (1677332,1060372), (1677436,67), (1677440,5), (1677444,1677168), (1677500,35), (1677532,19)]
private theorem heapChunkOK8 : heapChunk8.all wordOK = true := by kernel_rfl
private def heapChunk9 : Snapshot := [(1677548,67), (1677552,4), (1677556,1677696), (1677560,1), (1677612,67), (1677616,4), (1677620,1677808), (1677624,1), (1677676,19), (1677680,1), (1677684,1), (1677692,115), (1677696,1677680), (1677700,1060372), (1677804,67), (1677808,5)]
private theorem heapChunkOK9 : heapChunk9.all wordOK = true := by kernel_rfl
private def heapChunk10 : Snapshot := [(1677812,1679280), (1677868,35), (1677900,19), (1677916,67), (1677920,4), (1677924,1680416), (1677928,1), (1677980,67), (1677984,4), (1677988,1678064), (1677992,1), (1678044,19), (1678048,1), (1678052,1), (1678060,67), (1678064,5)]
private theorem heapChunkOK10 : heapChunk10.all wordOK = true := by kernel_rfl
private def heapChunk11 : Snapshot := [(1678068,1677904), (1678124,67), (1678128,5), (1678132,1677536), (1678188,67), (1678192,4), (1678196,1678336), (1678200,1), (1678252,67), (1678256,4), (1678260,1678448), (1678264,1), (1678316,19), (1678320,1), (1678324,1), (1678332,115)]
private theorem heapChunkOK11 : heapChunk11.all wordOK = true := by kernel_rfl
private def heapChunk12 : Snapshot := [(1678336,1678320), (1678340,1060372), (1678444,67), (1678448,5), (1678452,1670752), (1678508,35), (1678540,19), (1678556,67), (1678560,4), (1678564,1678704), (1678568,1), (1678620,67), (1678624,4), (1678628,1678816), (1678632,1), (1678684,19)]
private theorem heapChunkOK12 : heapChunk12.all wordOK = true := by kernel_rfl
private def heapChunk13 : Snapshot := [(1678688,1), (1678692,1), (1678700,115), (1678704,1678688), (1678708,1060372), (1678812,67), (1678816,5), (1678820,1678544), (1678876,35), (1678908,19), (1678924,67), (1678928,4), (1678932,1679072), (1678936,1), (1678988,67), (1678992,4)]
private theorem heapChunkOK13 : heapChunk13.all wordOK = true := by kernel_rfl
private def heapChunk14 : Snapshot := [(1678996,1679184), (1679000,1), (1679052,19), (1679056,1), (1679060,1), (1679068,115), (1679072,1679056), (1679076,1060372), (1679180,67), (1679184,5), (1679188,1678912), (1679244,35), (1679276,19), (1679292,147), (1679436,979), (1679460,4)]
private theorem heapChunkOK14 : heapChunk14.all wordOK = true := by kernel_rfl
private def heapChunk15 : Snapshot := [(1679464,1676400), (1679472,4), (1679476,1670768), (1679480,1), (1679484,4), (1679488,1670832), (1679492,1), (1679520,4), (1679524,1676768), (1679532,4), (1679536,1676448), (1679540,1), (1679544,4), (1679548,1676512), (1679552,1), (1679580,4)]
private theorem heapChunkOK15 : heapChunk15.all wordOK = true := by kernel_rfl
private def heapChunk16 : Snapshot := [(1679584,1677136), (1679592,4), (1679596,1676816), (1679600,1), (1679604,4), (1679608,1676880), (1679612,1), (1679640,4), (1679644,1677504), (1679652,4), (1679656,1677184), (1679660,1), (1679664,4), (1679668,1677248), (1679672,1), (1679700,4)]
private theorem heapChunkOK16 : heapChunk16.all wordOK = true := by kernel_rfl
private def heapChunk17 : Snapshot := [(1679704,1670720), (1679712,4), (1679716,1675968), (1679720,1), (1679724,4), (1679728,1676032), (1679732,1), (1679760,4), (1679764,1678512), (1679772,4), (1679776,1678192), (1679780,1), (1679784,4), (1679788,1678256), (1679792,1), (1679820,4)]
private theorem heapChunkOK17 : heapChunk17.all wordOK = true := by kernel_rfl
private def heapChunk18 : Snapshot := [(1679824,1678880), (1679832,4), (1679836,1678560), (1679840,1), (1679844,4), (1679848,1678624), (1679852,1), (1679880,4), (1679884,1679248), (1679892,4), (1679896,1678928), (1679900,1), (1679904,4), (1679908,1678992), (1679912,1), (1679940,4)]
private theorem heapChunkOK18 : heapChunk18.all wordOK = true := by kernel_rfl
private def heapChunk19 : Snapshot := [(1679944,1677872), (1679952,4), (1679956,1677552), (1679960,1), (1679964,4), (1679968,1677616), (1679972,1), (1680000,4), (1680004,1680528), (1680012,4), (1680016,1677920), (1680020,1), (1680024,4), (1680028,1677984), (1680032,1), (1680060,4)]
private theorem heapChunkOK19 : heapChunk19.all wordOK = true := by kernel_rfl
private def heapChunk20 : Snapshot := [(1680064,1680896), (1680072,4), (1680076,1680576), (1680080,1), (1680084,4), (1680088,1680640), (1680092,1), (1680412,115), (1680416,1678048), (1680420,1060372), (1680524,35), (1680556,19), (1680572,67), (1680576,4), (1680580,1680720), (1680584,1)]
private theorem heapChunkOK20 : heapChunk20.all wordOK = true := by kernel_rfl
private def heapChunk21 : Snapshot := [(1680636,67), (1680640,4), (1680644,1680832), (1680648,1), (1680700,19), (1680704,1), (1680708,1), (1680716,115), (1680720,1680704), (1680724,1060372), (1680828,67), (1680832,5), (1680836,1680560), (1680892,35), (1680924,8211)]
private theorem heapChunkOK21 : heapChunk21.all wordOK = true := by kernel_rfl

private theorem treeCheck : heapTree.words.all wordOK = true := by
  have eq : heapTree.words = heapChunk0 ++ heapChunk1 ++ heapChunk2 ++ heapChunk3 ++ heapChunk4 ++ heapChunk5 ++ heapChunk6 ++ heapChunk7 ++ heapChunk8 ++ heapChunk9 ++ heapChunk10 ++ heapChunk11 ++ heapChunk12 ++ heapChunk13 ++ heapChunk14 ++ heapChunk15 ++ heapChunk16 ++ heapChunk17 ++ heapChunk18 ++ heapChunk19 ++ heapChunk20 ++ heapChunk21 := by kernel_rfl
  rw [eq]
  simp only [List.all_append, heapChunkOK0, heapChunkOK1, heapChunkOK2, heapChunkOK3, heapChunkOK4, heapChunkOK5, heapChunkOK6, heapChunkOK7, heapChunkOK8, heapChunkOK9, heapChunkOK10, heapChunkOK11, heapChunkOK12, heapChunkOK13, heapChunkOK14, heapChunkOK15, heapChunkOK16, heapChunkOK17, heapChunkOK18, heapChunkOK19, heapChunkOK20, heapChunkOK21, Bool.and_self]
private theorem wordOfFrame {P : Nat → Prop} {m n : Mem} (h : Mem.EqOn P m n)
    (a : Nat) (ha : ∀ i, i<4 → P (a+i)) (v : BitVec 32) (hv : m.load32 a = some v) :
    n.load32 a = some v := by
  obtain ⟨fit,e⟩ := Mem.load32_eq_some_iff.mp hv
  exact Mem.load32_eq_some_iff.mpr ⟨by rw [h.size]; exact fit, (h.read32 a ha).trans e⟩

theorem layout (c : Mem) (h : Seed c) (hr : Trace.Models (released c) residual.get) :
    CatHeap.Layout (CatAppletWriterFrame.pre (matched c)) := by
  have fit := matchedFit c h
  have hf := callerFrame (matched c)
  refine ⟨by rw [hf.size, callerWrites.size]; omega, ?_⟩
  intro a v aligned found
  have ok := List.all_eq_true.mp treeCheck (a,v) (seedMem a v found)
  simp only [wordOK, Bool.and_eq_true, decide_eq_true_eq] at ok
  apply wordOfFrame hf a (by intro i hi; unfold region; omega)
  by_cases e : CatByteTrace.readLE newWords.get a 4 = some v
  · exact CatByteTrace.Width.read_ok .b32 _ a v
      (by change a+4 ≤ (callerWrites.effect (matched c)).size; rw [callerWrites.size]; omega)
      (CatByteTrace.readLE_ok (newModel _ fit) a 4 v e)
  · rw [if_neg e, Bool.and_eq_true, beq_iff_eq] at ok
    have hf' := CatAppletParseFrame.frame (.leaf callerWrites) (matched c) a (a+4) ok.2.1
    exact wordOfFrame hf' a (by intro i hi; omega) _ ((extendedModel c h hr).load a v aligned ok.2.2)

#print axioms layout
end CatAppletHeapLayout
