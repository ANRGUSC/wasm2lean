/- Exact readback of the flag layout after the checked parser cleanup.
   The extension consists of words which cleanup does not need to read but
   its caller will, and the six byte-sized flag payloads. -/
import CatAppletObservation
import CatDropMatchesData
import CatAppletPrefix
open Wasm2Lean CatHeapTrace CatStartupTrace CatAppletObservation
namespace CatAppletPostMatches
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option Elab.async false
set_option linter.all false

def extra : Snapshot := [(982432,16), (982436,1679296), (982440,11), (982444,16), (982448,1679440), (982452,11), (982456,0), (1060228,168611617), (1060232,326711319), (1060236,2648221438), (1060240,940130817), (1060340,1381155674), (1060344,3904275311), (1060348,476359815), (1060352,372940204), (1060380,1), (1060384,109), (1111800,1768322149), (1111804,1970169196), (1111828,1869116277), (1111832,1852124535), (1111836,1752396644), (1111840,1949136751), (1624168,0), (1624172,22960), (1670772,1676224), (1670776,1), (1670924,1670896), (1670928,1), (1675972,1676112), (1675976,1), (1676104,940130816), (1676112,1676096), (1676116,1060372), (1676224,1670912), (1676228,1060356), (1676452,1676592), (1676456,1), (1676592,1676576), (1676596,1060372), (1676820,1676960), (1676824,1), (1676960,1676944), (1676964,1060372), (1677188,1677328), (1677192,1), (1677328,1677312), (1677332,1060372), (1677556,1677696), (1677560,1), (1677688,0), (1677696,1677680), (1677700,1060372), (1677924,1680416), (1677928,1), (1678056,168611584), (1678196,1678336), (1678200,1), (1678336,1678320), (1678340,1060372), (1678564,1678704), (1678568,1), (1678704,1678688), (1678708,1060372), (1678932,1679072), (1678936,1), (1679072,1679056), (1679076,1060372), (1679296,1111802), (1679300,4), (1679304,1111812), (1679308,8), (1679312,1111769), (1679316,15), (1679320,1111800), (1679324,1), (1679328,1111829), (1679332,9), (1679336,1111806), (1679340,6), (1679344,1111756), (1679348,13), (1679352,1111801), (1679356,1), (1679360,1111838), (1679364,9), (1679368,1111784), (1679372,16), (1679440,1), (1679444,1381155674), (1679448,3904275311), (1679452,476359815), (1679456,372940204), (1679476,1670768), (1679480,1), (1679500,1), (1679504,168611617), (1679508,326711319), (1679512,2648221438), (1679516,940130817), (1679536,1676448), (1679540,1), (1679560,1), (1679564,168611617), (1679568,326711319), (1679572,2648221438), (1679576,940130817), (1679596,1676816), (1679600,1), (1679620,1), (1679624,168611617), (1679628,326711319), (1679632,2648221438), (1679636,940130817), (1679656,1677184), (1679660,1), (1679680,1), (1679684,168611617), (1679688,326711319), (1679692,2648221438), (1679696,940130817), (1679716,1675968), (1679720,1), (1679740,1), (1679744,168611617), (1679748,326711319), (1679752,2648221438), (1679756,940130817), (1679776,1678192), (1679780,1), (1679800,1), (1679804,168611617), (1679808,326711319), (1679812,2648221438), (1679816,940130817), (1679836,1678560), (1679840,1), (1679860,1), (1679864,168611617), (1679868,326711319), (1679872,2648221438), (1679876,940130817), (1679896,1678928), (1679900,1), (1679920,1), (1679924,168611617), (1679928,326711319), (1679932,2648221438), (1679936,940130817), (1679956,1677552), (1679960,1), (1679980,1), (1679984,168611617), (1679988,326711319), (1679992,2648221438), (1679996,940130817), (1680016,1677920), (1680020,1), (1680416,1678048), (1680420,1060372)]

structure Extra (m : Mem) : Prop where
  words : Trace.Models m extra.get
  byte1676584 : m.byte 1676584 = 0
  byte1676952 : m.byte 1676952 = 0
  byte1677320 : m.byte 1677320 = 0
  byte1678328 : m.byte 1678328 = 0
  byte1678696 : m.byte 1678696 = 0
  byte1679064 : m.byte 1679064 = 0

def after (m : Mem) : Mem := CatDropMatchesData.t0.effect m

theorem model (m : Mem) (seed : Trace.Models m CatDropMatchesData.seed)
    (h : Extra m) :
    Trace.Models (after m) (CatDropMatchesData.finalSnapshot ++ extra).get :=
  extOutput _ _ _ _ _ seed h.words CatDropMatchesData.verified

attribute [local irreducible] after

private theorem word {m : Mem} (h : Trace.Models m (CatDropMatchesData.finalSnapshot ++ extra).get)
    (a v : Nat) (ha : a % 4 = 0)
    (hv : (CatDropMatchesData.finalSnapshot ++ extra).get a = some v) :
    m.load32 a = some (BitVec.ofNat 32 v) := h.load a v ha hv

private theorem argFrame (m : Mem) : Mem.EqAbove 982424 m (CatAppletPrefix.argMatches m) := by
  dsimp only [CatAppletPrefix.argMatches, CatAppletPrefix.matchB, CatAppletPrefix.matchA]
  exact (Mem.EqAbove.write64 m 7213139875594256#64 (s := 982424) (a := 982408) (by decide)).trans
    ((Mem.EqAbove.write64 _ 11#64 (a := 982416) (by decide)).trans
    ((Mem.EqAbove.write32 _ 11#32 (a := 982404) (by decide)).trans
    ((Mem.EqAbove.write32 _ 1679296#32 (a := 982400) (by decide)).trans
      (Mem.EqAbove.write32 _ 16#32 (a := 982396) (by decide)))))

private theorem load8above {m n : Mem} (h : Mem.EqAbove 982424 m n) (a : Nat)
    (ha : 982424 ≤ a) (v : BitVec 8) (hv : m.load8 a = some v) : n.load8 a = some v := by
  obtain ⟨fit, e⟩ := Mem.load8_eq_some_iff.mp hv
  exact Mem.load8_eq_some_iff.mpr ⟨by rw [h.size]; exact fit, (Mem.EqAbove.read8 h ha).trans e⟩

private theorem load32above {m n : Mem} (h : Mem.EqAbove 982424 m n) (a : Nat)
    (ha : 982424 ≤ a) (v : BitVec 32) (hv : m.load32 a = some v) : n.load32 a = some v := by
  obtain ⟨fit, e⟩ := Mem.load32_eq_some_iff.mp hv
  exact Mem.load32_eq_some_iff.mpr ⟨by rw [h.size]; exact fit, (Mem.EqAbove.read32 h ha).trans e⟩

private theorem load64above {m n : Mem} (h : Mem.EqAbove 982424 m n) (a : Nat)
    (ha : 982424 ≤ a) (v : BitVec 64) (hv : m.load64 a = some v) : n.load64 a = some v := by
  obtain ⟨fit, e⟩ := Mem.load64_eq_some_iff.mp hv
  exact Mem.load64_eq_some_iff.mpr ⟨by rw [h.size]; exact fit, (Mem.EqAbove.read64 h ha).trans e⟩

theorem layout (m : Mem) (seed : Trace.Models m CatDropMatchesData.seed)
    (h : Extra m) : CatAppletFlags.Layout (CatAppletPrefix.argMatches (after m)) := by
  have hm := model m seed h
  have hf := argFrame (after m)
  have fit := hm.size
  constructor
  · dsimp only [CatAppletPrefix.argMatches, CatAppletPrefix.matchB, CatAppletPrefix.matchA]
    rw [Mem.load32_eq_some (by simp only [Mem.size_write32, Mem.size_write64]; omega)]
    simp (disch := decide) only [Mem.read32_write32_disjoint]
    apply congrArg some
    exact Mem.read32_write32_same (by simp only [Mem.size_write32, Mem.size_write64]; omega)
  · dsimp only [CatAppletPrefix.argMatches, CatAppletPrefix.matchB, CatAppletPrefix.matchA]
    rw [Mem.load32_eq_some (by simp only [Mem.size_write32, Mem.size_write64]; omega)]
    simp (disch := decide) only [Mem.read32_write32_disjoint]
    apply congrArg some
    exact Mem.read32_write32_same (by simp only [Mem.size_write32, Mem.size_write64]; omega)
  · rw [Mem.load32_eq_some (by dsimp only [CatAppletPrefix.argMatches, CatAppletPrefix.matchB, CatAppletPrefix.matchA]; simp only [Mem.size_write32, Mem.size_write64]; omega)]
    dsimp only [CatAppletPrefix.argMatches, CatAppletPrefix.matchB, CatAppletPrefix.matchA]
    simp (disch := decide) only [Mem.read32_write32_disjoint, Mem.read32_write64_disjoint]
    have hh := CatWordPairs.long_written (after m) 982408 7213139875594256#64 (by omega)
    have hq : (((after m).write64 982408 7213139875594256#64).load64 982408) = some (CatWordPairs.pair 16#32 1679440#32) := hh
    apply congrArg some
    exact (Mem.load32_eq_some_iff.mp ((CatWordPairs.split_pair hq).2)).2
  · rw [Mem.load32_eq_some (by dsimp only [CatAppletPrefix.argMatches, CatAppletPrefix.matchB, CatAppletPrefix.matchA]; simp only [Mem.size_write32, Mem.size_write64]; omega)]
    dsimp only [CatAppletPrefix.argMatches, CatAppletPrefix.matchB, CatAppletPrefix.matchA]
    simp (disch := decide) only [Mem.read32_write32_disjoint, Mem.read32_write64_disjoint]
    have hh := CatWordPairs.long_written ((after m).write64 982408 7213139875594256#64) 982416 11#64 (by simp only [Mem.size_write64] <;> omega)
    have hq : ((((after m).write64 982408 7213139875594256#64).write64 982416 11#64).load64 982416) = some (CatWordPairs.pair 11#32 0#32) := hh
    apply congrArg some
    exact (Mem.load32_eq_some_iff.mp ((CatWordPairs.split_pair hq).1)).2
  · apply load32above hf 1060380 (by decide)
    exact word hm 1060380 1 (by decide) (by kernel_rfl)
  · apply load32above hf 1060384 (by decide)
    exact word hm 1060384 109 (by decide) (by kernel_rfl)
  · apply load64above hf 1060228 (by decide)
    exact CatWordPairs.load_pair _ 1060228 168611617#32 326711319#32 (word hm 1060228 168611617 (by decide) (by kernel_rfl)) (word hm 1060232 326711319 (by decide) (by kernel_rfl))
  · apply load64above hf 1060236 (by decide)
    exact CatWordPairs.load_pair _ 1060236 2648221438#32 940130817#32 (word hm 1060236 2648221438 (by decide) (by kernel_rfl)) (word hm 1060240 940130817 (by decide) (by kernel_rfl))
  · apply load8above hf 1111800 (by decide)
    have hb := byteOfWord _ 1111800 0 1768322149#32 (word hm 1111800 1768322149 (by decide) (by kernel_rfl)) (by decide)
    rw [Mem.load8_eq_some (by omega), Mem.read8]
    change some (BitVec.ofNat 8 ((after m).byte (1111800+0)).toNat) = _
    rw [hb]
    rfl
  · apply load8above hf 1111801 (by decide)
    have hb := byteOfWord _ 1111800 1 1768322149#32 (word hm 1111800 1768322149 (by decide) (by kernel_rfl)) (by decide)
    rw [Mem.load8_eq_some (by omega), Mem.read8]
    change some (BitVec.ofNat 8 ((after m).byte (1111800+1)).toNat) = _
    rw [hb]
    rfl
  · apply load8above hf 1111829 (by decide)
    have hb := byteOfWord _ 1111828 1 1869116277#32 (word hm 1111828 1869116277 (by decide) (by kernel_rfl)) (by decide)
    rw [Mem.load8_eq_some (by omega), Mem.read8]
    change some (BitVec.ofNat 8 ((after m).byte (1111828+1)).toNat) = _
    rw [hb]
    rfl
  · apply load8above hf 1111830 (by decide)
    have hb := byteOfWord _ 1111828 2 1869116277#32 (word hm 1111828 1869116277 (by decide) (by kernel_rfl)) (by decide)
    rw [Mem.load8_eq_some (by omega), Mem.read8]
    change some (BitVec.ofNat 8 ((after m).byte (1111828+2)).toNat) = _
    rw [hb]
    rfl
  · apply load8above hf 1111831 (by decide)
    have hb := byteOfWord _ 1111828 3 1869116277#32 (word hm 1111828 1869116277 (by decide) (by kernel_rfl)) (by decide)
    rw [Mem.load8_eq_some (by omega), Mem.read8]
    change some (BitVec.ofNat 8 ((after m).byte (1111828+3)).toNat) = _
    rw [hb]
    rfl
  · apply load8above hf 1111832 (by decide)
    have hb := byteOfWord _ 1111832 0 1852124535#32 (word hm 1111832 1852124535 (by decide) (by kernel_rfl)) (by decide)
    rw [Mem.load8_eq_some (by omega), Mem.read8]
    change some (BitVec.ofNat 8 ((after m).byte (1111832+0)).toNat) = _
    rw [hb]
    rfl
  · apply load8above hf 1111833 (by decide)
    have hb := byteOfWord _ 1111832 1 1852124535#32 (word hm 1111832 1852124535 (by decide) (by kernel_rfl)) (by decide)
    rw [Mem.load8_eq_some (by omega), Mem.read8]
    change some (BitVec.ofNat 8 ((after m).byte (1111832+1)).toNat) = _
    rw [hb]
    rfl
  · apply load8above hf 1111834 (by decide)
    have hb := byteOfWord _ 1111832 2 1852124535#32 (word hm 1111832 1852124535 (by decide) (by kernel_rfl)) (by decide)
    rw [Mem.load8_eq_some (by omega), Mem.read8]
    change some (BitVec.ofNat 8 ((after m).byte (1111832+2)).toNat) = _
    rw [hb]
    rfl
  · apply load8above hf 1111838 (by decide)
    have hb := byteOfWord _ 1111836 2 1752396644#32 (word hm 1111836 1752396644 (by decide) (by kernel_rfl)) (by decide)
    rw [Mem.load8_eq_some (by omega), Mem.read8]
    change some (BitVec.ofNat 8 ((after m).byte (1111836+2)).toNat) = _
    rw [hb]
    rfl
  · apply load8above hf 1111839 (by decide)
    have hb := byteOfWord _ 1111836 3 1752396644#32 (word hm 1111836 1752396644 (by decide) (by kernel_rfl)) (by decide)
    rw [Mem.load8_eq_some (by omega), Mem.read8]
    change some (BitVec.ofNat 8 ((after m).byte (1111836+3)).toNat) = _
    rw [hb]
    rfl
  · apply load8above hf 1111840 (by decide)
    have hb := byteOfWord _ 1111840 0 1949136751#32 (word hm 1111840 1949136751 (by decide) (by kernel_rfl)) (by decide)
    rw [Mem.load8_eq_some (by omega), Mem.read8]
    change some (BitVec.ofNat 8 ((after m).byte (1111840+0)).toNat) = _
    rw [hb]
    rfl
  · apply load8above hf 1111841 (by decide)
    have hb := byteOfWord _ 1111840 1 1949136751#32 (word hm 1111840 1949136751 (by decide) (by kernel_rfl)) (by decide)
    rw [Mem.load8_eq_some (by omega), Mem.read8]
    change some (BitVec.ofNat 8 ((after m).byte (1111840+1)).toNat) = _
    rw [hb]
    rfl
  · apply load8above hf 1111842 (by decide)
    have hb := byteOfWord _ 1111840 2 1949136751#32 (word hm 1111840 1949136751 (by decide) (by kernel_rfl)) (by decide)
    rw [Mem.load8_eq_some (by omega), Mem.read8]
    change some (BitVec.ofNat 8 ((after m).byte (1111840+2)).toNat) = _
    rw [hb]
    rfl
  · apply load8above hf 1111843 (by decide)
    have hb := byteOfWord _ 1111840 3 1949136751#32 (word hm 1111840 1949136751 (by decide) (by kernel_rfl)) (by decide)
    rw [Mem.load8_eq_some (by omega), Mem.read8]
    change some (BitVec.ofNat 8 ((after m).byte (1111840+3)).toNat) = _
    rw [hb]
    rfl
  · apply load32above hf 1679300 (by decide)
    exact word hm 1679300 4 (by decide) (by kernel_rfl)
  · apply load32above hf 1679304 (by decide)
    exact word hm 1679304 1111812 (by decide) (by kernel_rfl)
  · apply load32above hf 1679308 (by decide)
    exact word hm 1679308 8 (by decide) (by kernel_rfl)
  · apply load32above hf 1679500 (by decide)
    exact word hm 1679500 1 (by decide) (by kernel_rfl)
  · apply load64above hf 1679504 (by decide)
    exact CatWordPairs.load_pair _ 1679504 168611617#32 326711319#32 (word hm 1679504 168611617 (by decide) (by kernel_rfl)) (word hm 1679508 326711319 (by decide) (by kernel_rfl))
  · apply load64above hf 1679512 (by decide)
    exact CatWordPairs.load_pair _ 1679512 2648221438#32 940130817#32 (word hm 1679512 2648221438 (by decide) (by kernel_rfl)) (word hm 1679516 940130817 (by decide) (by kernel_rfl))
  · apply load32above hf 1679536 (by decide)
    exact word hm 1679536 1676448 (by decide) (by kernel_rfl)
  · apply load32above hf 1679540 (by decide)
    exact word hm 1679540 1 (by decide) (by kernel_rfl)
  · apply load32above hf 1676456 (by decide)
    exact word hm 1676456 1 (by decide) (by kernel_rfl)
  · apply load32above hf 1676452 (by decide)
    exact word hm 1676452 1676592 (by decide) (by kernel_rfl)
  · apply load32above hf 1676592 (by decide)
    exact word hm 1676592 1676576 (by decide) (by kernel_rfl)
  · apply load32above hf 1676596 (by decide)
    exact word hm 1676596 1060372 (by decide) (by kernel_rfl)
  · apply load8above hf 1676584 (by decide)
    rw [Mem.load8_eq_some (by omega), Mem.read8]
    change some (BitVec.ofNat 8 ((after m).byte 1676584).toNat) = _
    rw [after, pathPreserve _ _ _ (by kernel_rfl), h.byte1676584]
    rfl
  · apply load32above hf 1679312 (by decide)
    exact word hm 1679312 1111769 (by decide) (by kernel_rfl)
  · apply load32above hf 1679316 (by decide)
    exact word hm 1679316 15 (by decide) (by kernel_rfl)
  · apply load32above hf 1679560 (by decide)
    exact word hm 1679560 1 (by decide) (by kernel_rfl)
  · apply load64above hf 1679564 (by decide)
    exact CatWordPairs.load_pair _ 1679564 168611617#32 326711319#32 (word hm 1679564 168611617 (by decide) (by kernel_rfl)) (word hm 1679568 326711319 (by decide) (by kernel_rfl))
  · apply load64above hf 1679572 (by decide)
    exact CatWordPairs.load_pair _ 1679572 2648221438#32 940130817#32 (word hm 1679572 2648221438 (by decide) (by kernel_rfl)) (word hm 1679576 940130817 (by decide) (by kernel_rfl))
  · apply load32above hf 1679596 (by decide)
    exact word hm 1679596 1676816 (by decide) (by kernel_rfl)
  · apply load32above hf 1679600 (by decide)
    exact word hm 1679600 1 (by decide) (by kernel_rfl)
  · apply load32above hf 1676824 (by decide)
    exact word hm 1676824 1 (by decide) (by kernel_rfl)
  · apply load32above hf 1676820 (by decide)
    exact word hm 1676820 1676960 (by decide) (by kernel_rfl)
  · apply load32above hf 1676960 (by decide)
    exact word hm 1676960 1676944 (by decide) (by kernel_rfl)
  · apply load32above hf 1676964 (by decide)
    exact word hm 1676964 1060372 (by decide) (by kernel_rfl)
  · apply load8above hf 1676952 (by decide)
    rw [Mem.load8_eq_some (by omega), Mem.read8]
    change some (BitVec.ofNat 8 ((after m).byte 1676952).toNat) = _
    rw [after, pathPreserve _ _ _ (by kernel_rfl), h.byte1676952]
    rfl
  · apply load32above hf 1679320 (by decide)
    exact word hm 1679320 1111800 (by decide) (by kernel_rfl)
  · apply load32above hf 1679324 (by decide)
    exact word hm 1679324 1 (by decide) (by kernel_rfl)
  · apply load32above hf 1679620 (by decide)
    exact word hm 1679620 1 (by decide) (by kernel_rfl)
  · apply load64above hf 1679624 (by decide)
    exact CatWordPairs.load_pair _ 1679624 168611617#32 326711319#32 (word hm 1679624 168611617 (by decide) (by kernel_rfl)) (word hm 1679628 326711319 (by decide) (by kernel_rfl))
  · apply load64above hf 1679632 (by decide)
    exact CatWordPairs.load_pair _ 1679632 2648221438#32 940130817#32 (word hm 1679632 2648221438 (by decide) (by kernel_rfl)) (word hm 1679636 940130817 (by decide) (by kernel_rfl))
  · apply load32above hf 1679656 (by decide)
    exact word hm 1679656 1677184 (by decide) (by kernel_rfl)
  · apply load32above hf 1679660 (by decide)
    exact word hm 1679660 1 (by decide) (by kernel_rfl)
  · apply load32above hf 1677192 (by decide)
    exact word hm 1677192 1 (by decide) (by kernel_rfl)
  · apply load32above hf 1677188 (by decide)
    exact word hm 1677188 1677328 (by decide) (by kernel_rfl)
  · apply load32above hf 1677328 (by decide)
    exact word hm 1677328 1677312 (by decide) (by kernel_rfl)
  · apply load32above hf 1677332 (by decide)
    exact word hm 1677332 1060372 (by decide) (by kernel_rfl)
  · apply load8above hf 1677320 (by decide)
    rw [Mem.load8_eq_some (by omega), Mem.read8]
    change some (BitVec.ofNat 8 ((after m).byte 1677320).toNat) = _
    rw [after, pathPreserve _ _ _ (by kernel_rfl), h.byte1677320]
    rfl
  · apply load32above hf 1679328 (by decide)
    exact word hm 1679328 1111829 (by decide) (by kernel_rfl)
  · apply load32above hf 1679332 (by decide)
    exact word hm 1679332 9 (by decide) (by kernel_rfl)
  · apply load32above hf 1679680 (by decide)
    exact word hm 1679680 1 (by decide) (by kernel_rfl)
  · apply load64above hf 1679684 (by decide)
    exact CatWordPairs.load_pair _ 1679684 168611617#32 326711319#32 (word hm 1679684 168611617 (by decide) (by kernel_rfl)) (word hm 1679688 326711319 (by decide) (by kernel_rfl))
  · apply load64above hf 1679692 (by decide)
    exact CatWordPairs.load_pair _ 1679692 2648221438#32 940130817#32 (word hm 1679692 2648221438 (by decide) (by kernel_rfl)) (word hm 1679696 940130817 (by decide) (by kernel_rfl))
  · apply load32above hf 1679716 (by decide)
    exact word hm 1679716 1675968 (by decide) (by kernel_rfl)
  · apply load32above hf 1679720 (by decide)
    exact word hm 1679720 1 (by decide) (by kernel_rfl)
  · apply load32above hf 1675976 (by decide)
    exact word hm 1675976 1 (by decide) (by kernel_rfl)
  · apply load32above hf 1675972 (by decide)
    exact word hm 1675972 1676112 (by decide) (by kernel_rfl)
  · apply load32above hf 1676112 (by decide)
    exact word hm 1676112 1676096 (by decide) (by kernel_rfl)
  · apply load32above hf 1676116 (by decide)
    exact word hm 1676116 1060372 (by decide) (by kernel_rfl)
  · apply load8above hf 1676104 (by decide)
    have hb := byteOfWord _ 1676104 0 940130816#32 (word hm 1676104 940130816 (by decide) (by kernel_rfl)) (by decide)
    rw [Mem.load8_eq_some (by omega), Mem.read8]
    change some (BitVec.ofNat 8 ((after m).byte (1676104+0)).toNat) = _
    rw [hb]
    rfl
  · apply load32above hf 1679336 (by decide)
    exact word hm 1679336 1111806 (by decide) (by kernel_rfl)
  · apply load32above hf 1679340 (by decide)
    exact word hm 1679340 6 (by decide) (by kernel_rfl)
  · apply load32above hf 1679740 (by decide)
    exact word hm 1679740 1 (by decide) (by kernel_rfl)
  · apply load64above hf 1679744 (by decide)
    exact CatWordPairs.load_pair _ 1679744 168611617#32 326711319#32 (word hm 1679744 168611617 (by decide) (by kernel_rfl)) (word hm 1679748 326711319 (by decide) (by kernel_rfl))
  · apply load64above hf 1679752 (by decide)
    exact CatWordPairs.load_pair _ 1679752 2648221438#32 940130817#32 (word hm 1679752 2648221438 (by decide) (by kernel_rfl)) (word hm 1679756 940130817 (by decide) (by kernel_rfl))
  · apply load32above hf 1679776 (by decide)
    exact word hm 1679776 1678192 (by decide) (by kernel_rfl)
  · apply load32above hf 1679780 (by decide)
    exact word hm 1679780 1 (by decide) (by kernel_rfl)
  · apply load32above hf 1678200 (by decide)
    exact word hm 1678200 1 (by decide) (by kernel_rfl)
  · apply load32above hf 1678196 (by decide)
    exact word hm 1678196 1678336 (by decide) (by kernel_rfl)
  · apply load32above hf 1678336 (by decide)
    exact word hm 1678336 1678320 (by decide) (by kernel_rfl)
  · apply load32above hf 1678340 (by decide)
    exact word hm 1678340 1060372 (by decide) (by kernel_rfl)
  · apply load8above hf 1678328 (by decide)
    rw [Mem.load8_eq_some (by omega), Mem.read8]
    change some (BitVec.ofNat 8 ((after m).byte 1678328).toNat) = _
    rw [after, pathPreserve _ _ _ (by kernel_rfl), h.byte1678328]
    rfl
  · apply load32above hf 1679344 (by decide)
    exact word hm 1679344 1111756 (by decide) (by kernel_rfl)
  · apply load32above hf 1679348 (by decide)
    exact word hm 1679348 13 (by decide) (by kernel_rfl)
  · apply load32above hf 1679800 (by decide)
    exact word hm 1679800 1 (by decide) (by kernel_rfl)
  · apply load64above hf 1679804 (by decide)
    exact CatWordPairs.load_pair _ 1679804 168611617#32 326711319#32 (word hm 1679804 168611617 (by decide) (by kernel_rfl)) (word hm 1679808 326711319 (by decide) (by kernel_rfl))
  · apply load64above hf 1679812 (by decide)
    exact CatWordPairs.load_pair _ 1679812 2648221438#32 940130817#32 (word hm 1679812 2648221438 (by decide) (by kernel_rfl)) (word hm 1679816 940130817 (by decide) (by kernel_rfl))
  · apply load32above hf 1679836 (by decide)
    exact word hm 1679836 1678560 (by decide) (by kernel_rfl)
  · apply load32above hf 1679840 (by decide)
    exact word hm 1679840 1 (by decide) (by kernel_rfl)
  · apply load32above hf 1678568 (by decide)
    exact word hm 1678568 1 (by decide) (by kernel_rfl)
  · apply load32above hf 1678564 (by decide)
    exact word hm 1678564 1678704 (by decide) (by kernel_rfl)
  · apply load32above hf 1678704 (by decide)
    exact word hm 1678704 1678688 (by decide) (by kernel_rfl)
  · apply load32above hf 1678708 (by decide)
    exact word hm 1678708 1060372 (by decide) (by kernel_rfl)
  · apply load8above hf 1678696 (by decide)
    rw [Mem.load8_eq_some (by omega), Mem.read8]
    change some (BitVec.ofNat 8 ((after m).byte 1678696).toNat) = _
    rw [after, pathPreserve _ _ _ (by kernel_rfl), h.byte1678696]
    rfl
  · apply load32above hf 1679352 (by decide)
    exact word hm 1679352 1111801 (by decide) (by kernel_rfl)
  · apply load32above hf 1679356 (by decide)
    exact word hm 1679356 1 (by decide) (by kernel_rfl)
  · apply load32above hf 1679860 (by decide)
    exact word hm 1679860 1 (by decide) (by kernel_rfl)
  · apply load64above hf 1679864 (by decide)
    exact CatWordPairs.load_pair _ 1679864 168611617#32 326711319#32 (word hm 1679864 168611617 (by decide) (by kernel_rfl)) (word hm 1679868 326711319 (by decide) (by kernel_rfl))
  · apply load64above hf 1679872 (by decide)
    exact CatWordPairs.load_pair _ 1679872 2648221438#32 940130817#32 (word hm 1679872 2648221438 (by decide) (by kernel_rfl)) (word hm 1679876 940130817 (by decide) (by kernel_rfl))
  · apply load32above hf 1679896 (by decide)
    exact word hm 1679896 1678928 (by decide) (by kernel_rfl)
  · apply load32above hf 1679900 (by decide)
    exact word hm 1679900 1 (by decide) (by kernel_rfl)
  · apply load32above hf 1678936 (by decide)
    exact word hm 1678936 1 (by decide) (by kernel_rfl)
  · apply load32above hf 1678932 (by decide)
    exact word hm 1678932 1679072 (by decide) (by kernel_rfl)
  · apply load32above hf 1679072 (by decide)
    exact word hm 1679072 1679056 (by decide) (by kernel_rfl)
  · apply load32above hf 1679076 (by decide)
    exact word hm 1679076 1060372 (by decide) (by kernel_rfl)
  · apply load8above hf 1679064 (by decide)
    rw [Mem.load8_eq_some (by omega), Mem.read8]
    change some (BitVec.ofNat 8 ((after m).byte 1679064).toNat) = _
    rw [after, pathPreserve _ _ _ (by kernel_rfl), h.byte1679064]
    rfl
  · apply load32above hf 1679360 (by decide)
    exact word hm 1679360 1111838 (by decide) (by kernel_rfl)
  · apply load32above hf 1679364 (by decide)
    exact word hm 1679364 9 (by decide) (by kernel_rfl)
  · apply load32above hf 1679920 (by decide)
    exact word hm 1679920 1 (by decide) (by kernel_rfl)
  · apply load64above hf 1679924 (by decide)
    exact CatWordPairs.load_pair _ 1679924 168611617#32 326711319#32 (word hm 1679924 168611617 (by decide) (by kernel_rfl)) (word hm 1679928 326711319 (by decide) (by kernel_rfl))
  · apply load64above hf 1679932 (by decide)
    exact CatWordPairs.load_pair _ 1679932 2648221438#32 940130817#32 (word hm 1679932 2648221438 (by decide) (by kernel_rfl)) (word hm 1679936 940130817 (by decide) (by kernel_rfl))
  · apply load32above hf 1679956 (by decide)
    exact word hm 1679956 1677552 (by decide) (by kernel_rfl)
  · apply load32above hf 1679960 (by decide)
    exact word hm 1679960 1 (by decide) (by kernel_rfl)
  · apply load32above hf 1677560 (by decide)
    exact word hm 1677560 1 (by decide) (by kernel_rfl)
  · apply load32above hf 1677556 (by decide)
    exact word hm 1677556 1677696 (by decide) (by kernel_rfl)
  · apply load32above hf 1677696 (by decide)
    exact word hm 1677696 1677680 (by decide) (by kernel_rfl)
  · apply load32above hf 1677700 (by decide)
    exact word hm 1677700 1060372 (by decide) (by kernel_rfl)
  · apply load8above hf 1677688 (by decide)
    have hb := byteOfWord _ 1677688 0 0#32 (word hm 1677688 0 (by decide) (by kernel_rfl)) (by decide)
    rw [Mem.load8_eq_some (by omega), Mem.read8]
    change some (BitVec.ofNat 8 ((after m).byte (1677688+0)).toNat) = _
    rw [hb]
    rfl
  · apply load32above hf 1679368 (by decide)
    exact word hm 1679368 1111784 (by decide) (by kernel_rfl)
  · apply load32above hf 1679372 (by decide)
    exact word hm 1679372 16 (by decide) (by kernel_rfl)
  · apply load32above hf 1679980 (by decide)
    exact word hm 1679980 1 (by decide) (by kernel_rfl)
  · apply load64above hf 1679984 (by decide)
    exact CatWordPairs.load_pair _ 1679984 168611617#32 326711319#32 (word hm 1679984 168611617 (by decide) (by kernel_rfl)) (word hm 1679988 326711319 (by decide) (by kernel_rfl))
  · apply load64above hf 1679992 (by decide)
    exact CatWordPairs.load_pair _ 1679992 2648221438#32 940130817#32 (word hm 1679992 2648221438 (by decide) (by kernel_rfl)) (word hm 1679996 940130817 (by decide) (by kernel_rfl))
  · apply load32above hf 1680016 (by decide)
    exact word hm 1680016 1677920 (by decide) (by kernel_rfl)
  · apply load32above hf 1680020 (by decide)
    exact word hm 1680020 1 (by decide) (by kernel_rfl)
  · apply load32above hf 1677928 (by decide)
    exact word hm 1677928 1 (by decide) (by kernel_rfl)
  · apply load32above hf 1677924 (by decide)
    exact word hm 1677924 1680416 (by decide) (by kernel_rfl)
  · apply load32above hf 1680416 (by decide)
    exact word hm 1680416 1678048 (by decide) (by kernel_rfl)
  · apply load32above hf 1680420 (by decide)
    exact word hm 1680420 1060372 (by decide) (by kernel_rfl)
  · apply load8above hf 1678056 (by decide)
    have hb := byteOfWord _ 1678056 0 168611584#32 (word hm 1678056 168611584 (by decide) (by kernel_rfl)) (by decide)
    rw [Mem.load8_eq_some (by omega), Mem.read8]
    change some (BitVec.ofNat 8 ((after m).byte (1678056+0)).toNat) = _
    rw [hb]
    rfl

#print axioms layout
end CatAppletPostMatches
