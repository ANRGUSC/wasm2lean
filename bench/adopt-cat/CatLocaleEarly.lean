/- Eliminate the first eleven canonical locale frames from the assumptions
   of the original composed command proof. The remaining three helper
   results and their downstream layouts are explicit in Tail. -/
import CatLocale
import CatFormat
import CatFormatTimeline

open Wasm2Lean Coreutils Wasi CatDefaultArguments
namespace CatLocaleEarly
set_option maxHeartbeats 500000
set_option maxRecDepth 100000
set_option Elab.async false

def prior (stdin : List UInt8) : World State :=
  ⟨catInitial stdin, ⟨.imp 4,[.i32 1047404#32,.i32 1047400#32],25,some [.i32 0#32]⟩ :: (argWorld stdin).trace⟩

def frames (stdin : List UInt8) (late32 late41 late45 : CatLocale.Room) : CatLocale.Frames (CatFound.found stdin) :=
  ⟨by rw [CatFound.size]; decide,
   ⟨CatFormatTimeline.m7 stdin, by rw [CatFormatTimeline.size7]; decide⟩,
   ⟨CatFormatTimeline.m11 stdin, by rw [CatFormatTimeline.size11]; decide⟩,
   late32, late41, late45⟩

theorem formatCall (strict : Bool) (nan : NanChoice) (stdin : List UInt8) :
    f43 (Wasi.host Coreutils.module nan strict) 92 (CatFormatTimeline.m6 stdin) (argWorld stdin)
      1047792#32 0#32 1048192#32 1049237#32 1048048#32 =
      .ok [] ⟨CatFormatTimeline.m7 stdin, [.i32 1047792#32,.i32 0#32],argWorld stdin⟩ :=
  CatFormat.run_model _ _ _ rfl (by rw [CatFormatTimeline.size6]; decide) (CatFormatSeed.models stdin)

theorem lookupCall (strict : Bool) (nan : NanChoice) (stdin : List UInt8) :
    f147 (Wasi.host Coreutils.module nan strict) 92 (CatFormatTimeline.m10 stdin) (argWorld stdin)
      1047792#32 0#32 1047928#32 1613996#32 4#32 =
      .ok [] ⟨CatFormatTimeline.m11 stdin, [.i32 1047792#32,.i32 0#32],prior stdin⟩ := by
  exact CatFormatTimeline.lookup strict nan 81 stdin (argWorld stdin).trace

/-- Only post-environment-lookup obligations remain. -/
structure Tail (strict : Bool) (nan : NanChoice) (stdin : List UInt8)
    (late32 late41 late45 : CatLocale.Room) (mem : Mem) : Prop where
  load8_n13_1 : Mem.load8 ((frames stdin late32 late41 late45).snap 12) 1112784 = some 83#8
  load32_n13_3 : Mem.load32 ((frames stdin late32 late41 late45).snap 13) 1112780 = some 1429040741#32
  f455_n29_0 : f455 (Wasi.host Coreutils.module nan strict) (92) ((frames stdin late32 late41 late45).snap 31) (prior stdin) 1047792#32 0#32 1048192#32 1624928#32 5#32 =
    .ok [] ⟨(frames stdin late32 late41 late45).snap 32, [.i32 1047792#32, .i32 0#32], (prior stdin)⟩
  load8_n29_1 : Mem.load8 ((frames stdin late32 late41 late45).snap 32) 1048192 = some 101#8
  load64_n30_0 : Mem.load64 ((frames stdin late32 late41 late45).snap 32) 1048208 = some 91624537325568#64
  load64_n30_2 : Mem.load64 ((frames stdin late32 late41 late45).snap 33) 1048200 = some 91624537325823#64
  load64_n30_4 : Mem.load64 ((frames stdin late32 late41 late45).snap 34) 1048192 = some 28261#64
  load32_n31_1 : Mem.load32 ((frames stdin late32 late41 late45).snap 36) 1048052 = some 1624928#32
  layout36 : CatLocaleFree.Second ((frames stdin late32 late41 late45).snap 36)
  f455_n35_0 : f455 (Wasi.host Coreutils.module nan strict) (92) ((frames stdin late32 late41 late45).snap 40) (prior stdin) 1047792#32 0#32 1048192#32 1112780#32 5#32 =
    .ok [] ⟨(frames stdin late32 late41 late45).snap 41, [.i32 1047792#32, .i32 0#32], (prior stdin)⟩
  load8_n35_1 : Mem.load8 ((frames stdin late32 late41 late45).snap 41) 1048192 = some 101#8
  load64_n36_0 : Mem.load64 ((frames stdin late32 late41 late45).snap 41) 1048208 = some 91624537325568#64
  load64_n36_2 : Mem.load64 ((frames stdin late32 late41 late45).snap 42) 1048200 = some 91624537325823#64
  load64_n36_4 : Mem.load64 ((frames stdin late32 late41 late45).snap 43) 1048192 = some 28261#64
  load32_n36_6 : Mem.load32 ((frames stdin late32 late41 late45).snap 44) 1047800 = some 1624688#32
  load32_n36_7 : Mem.load32 ((frames stdin late32 late41 late45).snap 44) 1047804 = some 3#32
  f660_n36_8 : f660 (Wasi.host Coreutils.module nan strict) (92) ((frames stdin late32 late41 late45).snap 44) (prior stdin) 1047792#32 0#32 1048192#32 1047928#32 1624688#32 3#32 =
    .ok [] ⟨(frames stdin late32 late41 late45).snap 45, [.i32 1047792#32, .i32 0#32], (prior stdin)⟩
  load64_n36_9 : Mem.load64 ((frames stdin late32 late41 late45).snap 45) 1048196 = some 4296592224#64
  load64_n36_11 : Mem.load64 ((frames stdin late32 late41 late45).snap 46) 1048204 = some 7120849618337796#64
  load64_n36_13 : Mem.load64 ((frames stdin late32 late41 late45).snap 47) 1048212 = some 121380070752258#64
  load64_n36_15 : Mem.load64 ((frames stdin late32 late41 late45).snap 48) 1048220 = some 1095216660480#64
  load64_n36_17 : Mem.load64 ((frames stdin late32 late41 late45).snap 49) 1048228 = some 21333#64
  load64_n36_19 : Mem.load64 ((frames stdin late32 late41 late45).snap 50) 1048236 = some 1047928#64
  load32_n36_21 : Mem.load32 ((frames stdin late32 late41 late45).snap 51) 1048192 = some 1#32
  load32_n37_0 : Mem.load32 ((frames stdin late32 late41 late45).snap 51) 1048284 = some 0#32
  load64_n37_2 : Mem.load64 ((frames stdin late32 late41 late45).snap 52) 1048276 = some 0#64
  load64_n37_4 : Mem.load64 ((frames stdin late32 late41 late45).snap 53) 1048268 = some 382252089367#64
  load64_n37_6 : Mem.load64 ((frames stdin late32 late41 late45).snap 54) 1048260 = some 545462508896#64
  load64_n37_8 : Mem.load64 ((frames stdin late32 late41 late45).snap 55) 1048252 = some 0#64
  load64_n37_10 : Mem.load64 ((frames stdin late32 late41 late45).snap 56) 1048244 = some 0#64
  load8_lang_1047856 : Mem.load8 ((frames stdin late32 late41 late45).snap 63) 1047856 = some 101#8
  load8_lang_1047857 : Mem.load8 ((frames stdin late32 late41 late45).snap 63) 1047857 = some 110#8
  load8_lang_1047858 : Mem.load8 ((frames stdin late32 late41 late45).snap 63) 1047858 = some 0#8
  load8_lang_1047859 : Mem.load8 ((frames stdin late32 late41 late45).snap 63) 1047859 = some 0#8
  load8_lang_1047860 : Mem.load8 ((frames stdin late32 late41 late45).snap 63) 1047860 = some 0#8
  load8_lang_1047861 : Mem.load8 ((frames stdin late32 late41 late45).snap 63) 1047861 = some 0#8
  load8_lang_1047862 : Mem.load8 ((frames stdin late32 late41 late45).snap 63) 1047862 = some 0#8
  load8_lang_1047863 : Mem.load8 ((frames stdin late32 late41 late45).snap 63) 1047863 = some 0#8
  load8_lang_1047864 : Mem.load8 ((frames stdin late32 late41 late45).snap 63) 1047864 = some 255#8
  load8_lang_1047868 : Mem.load8 ((frames stdin late32 late41 late45).snap 63) 1047868 = some 85#8
  load8_lang_1047869 : Mem.load8 ((frames stdin late32 late41 late45).snap 63) 1047869 = some 83#8
  load8_lang_1047870 : Mem.load8 ((frames stdin late32 late41 late45).snap 63) 1047870 = some 0#8
  load8_lang_1047871 : Mem.load8 ((frames stdin late32 late41 late45).snap 63) 1047871 = some 0#8
  load32_lang_1047872 : Mem.load32 ((frames stdin late32 late41 late45).snap 63) 1047872 = some 0#32
  load8_lang_1047928 : Mem.load8 ((frames stdin late32 late41 late45).snap 63) 1047928 = some 101#8
  load8_lang_1047929 : Mem.load8 ((frames stdin late32 late41 late45).snap 63) 1047929 = some 110#8
  load8_lang_1047930 : Mem.load8 ((frames stdin late32 late41 late45).snap 63) 1047930 = some 0#8
  load8_lang_1047931 : Mem.load8 ((frames stdin late32 late41 late45).snap 63) 1047931 = some 0#8
  load8_lang_1047932 : Mem.load8 ((frames stdin late32 late41 late45).snap 63) 1047932 = some 0#8
  load8_lang_1047933 : Mem.load8 ((frames stdin late32 late41 late45).snap 63) 1047933 = some 0#8
  load8_lang_1047934 : Mem.load8 ((frames stdin late32 late41 late45).snap 63) 1047934 = some 0#8
  load8_lang_1047935 : Mem.load8 ((frames stdin late32 late41 late45).snap 63) 1047935 = some 0#8
  load8_lang_1047936 : Mem.load8 ((frames stdin late32 late41 late45).snap 63) 1047936 = some 255#8
  load8_lang_1047940 : Mem.load8 ((frames stdin late32 late41 late45).snap 63) 1047940 = some 85#8
  load8_lang_1047941 : Mem.load8 ((frames stdin late32 late41 late45).snap 63) 1047941 = some 83#8
  load8_lang_1047942 : Mem.load8 ((frames stdin late32 late41 late45).snap 63) 1047942 = some 0#8
  load8_lang_1047943 : Mem.load8 ((frames stdin late32 late41 late45).snap 63) 1047943 = some 0#8
  load32_lang_1047944 : Mem.load32 ((frames stdin late32 late41 late45).snap 63) 1047944 = some 0#32
  load32_n41_0 : Mem.load32 ((frames stdin late32 late41 late45).snap 76) 1623456 = some 0#32
  load32_n41_2 : Mem.load32 ((frames stdin late32 late41 late45).snap 77) 1623460 = some 4294967295#32
  load32_n43_29 : Mem.load32 ((frames stdin late32 late41 late45).snap 93) 1047944 = some 0#32
  load32_n46_0 : Mem.load32 ((frames stdin late32 late41 late45).snap 93) 1623952 = some 0#32
  load32_n49_0 : Mem.load32 ((frames stdin late32 late41 late45).snap 93) 1047804 = some 3#32
  load32_n49_1 : Mem.load32 ((frames stdin late32 late41 late45).snap 93) 1047800 = some 1624688#32
  layout94 : CatLocaleAlloc.Layout49 ((frames stdin late32 late41 late45).snap 94)
  loadVictimSize : Mem.load32 ((frames stdin late32 late41 late45).snap 94) 1624168 = some 16#32
  loadVictim : Mem.load32 ((frames stdin late32 late41 late45).snap 94) 1624180 = some 1658984#32
  loadNext : Mem.load32 ((frames stdin late32 late41 late45).snap 94) 1659004 = some 50#32
  load32_n52_0 : Mem.load32 ((frames stdin late32 late41 late45).snap 96) 1623652 = some 4294967295#32
  load32_n56_5 : Mem.load32 ((frames stdin late32 late41 late45).snap 101) 1047872 = some 0#32
  layout101 : CatLocaleDrop.Layout ((frames stdin late32 late41 late45).snap 101)
  post : CatLocaleDrop.result ((frames stdin late32 late41 late45).snap 101) = mem

def inputs (strict : Bool) (nan : NanChoice) (stdin : List UInt8)
    (late32 late41 late45 : CatLocale.Room) (mem : Mem)
    (h : Tail strict nan stdin late32 late41 late45 mem) :
    CatLocale.Inputs (Wasi.host Coreutils.module nan strict) 81 (CatFound.found stdin) mem (argWorld stdin) (prior stdin) where
  frames := frames stdin late32 late41 late45
  f43_n4_3 := formatCall strict nan stdin
  load8_n4_4 := CatFormatTimeline.tag7 stdin
  load64_n6_1 := CatFormatTimeline.record8 stdin
  load32_n6_3 := CatFormatTimeline.length9 stdin
  load32_n6_5 := CatFormatTimeline.flag10 stdin
  load32_n6_6 := CatFormatTimeline.sentinel10 stdin
  f147_n9_0 := lookupCall strict nan stdin
  load32_n9_1 := CatFormatTimeline.tag11 stdin
  layout11 := CatFormatTimeline.allocation11 stdin
  load8_n13_1 := h.load8_n13_1
  load32_n13_3 := h.load32_n13_3
  loadTree := CatFormatTimeline.tree11 stdin
  loadCapacity := CatFormatTimeline.capacity11 stdin
  f455_n29_0 := h.f455_n29_0
  load8_n29_1 := h.load8_n29_1
  load64_n30_0 := h.load64_n30_0
  load64_n30_2 := h.load64_n30_2
  load64_n30_4 := h.load64_n30_4
  load32_n31_1 := h.load32_n31_1
  layout36 := h.layout36
  f455_n35_0 := h.f455_n35_0
  load8_n35_1 := h.load8_n35_1
  load64_n36_0 := h.load64_n36_0
  load64_n36_2 := h.load64_n36_2
  load64_n36_4 := h.load64_n36_4
  load32_n36_6 := h.load32_n36_6
  load32_n36_7 := h.load32_n36_7
  f660_n36_8 := h.f660_n36_8
  load64_n36_9 := h.load64_n36_9
  load64_n36_11 := h.load64_n36_11
  load64_n36_13 := h.load64_n36_13
  load64_n36_15 := h.load64_n36_15
  load64_n36_17 := h.load64_n36_17
  load64_n36_19 := h.load64_n36_19
  load32_n36_21 := h.load32_n36_21
  load32_n37_0 := h.load32_n37_0
  load64_n37_2 := h.load64_n37_2
  load64_n37_4 := h.load64_n37_4
  load64_n37_6 := h.load64_n37_6
  load64_n37_8 := h.load64_n37_8
  load64_n37_10 := h.load64_n37_10
  load8_lang_1047856 := h.load8_lang_1047856
  load8_lang_1047857 := h.load8_lang_1047857
  load8_lang_1047858 := h.load8_lang_1047858
  load8_lang_1047859 := h.load8_lang_1047859
  load8_lang_1047860 := h.load8_lang_1047860
  load8_lang_1047861 := h.load8_lang_1047861
  load8_lang_1047862 := h.load8_lang_1047862
  load8_lang_1047863 := h.load8_lang_1047863
  load8_lang_1047864 := h.load8_lang_1047864
  load8_lang_1047868 := h.load8_lang_1047868
  load8_lang_1047869 := h.load8_lang_1047869
  load8_lang_1047870 := h.load8_lang_1047870
  load8_lang_1047871 := h.load8_lang_1047871
  load32_lang_1047872 := h.load32_lang_1047872
  load8_lang_1047928 := h.load8_lang_1047928
  load8_lang_1047929 := h.load8_lang_1047929
  load8_lang_1047930 := h.load8_lang_1047930
  load8_lang_1047931 := h.load8_lang_1047931
  load8_lang_1047932 := h.load8_lang_1047932
  load8_lang_1047933 := h.load8_lang_1047933
  load8_lang_1047934 := h.load8_lang_1047934
  load8_lang_1047935 := h.load8_lang_1047935
  load8_lang_1047936 := h.load8_lang_1047936
  load8_lang_1047940 := h.load8_lang_1047940
  load8_lang_1047941 := h.load8_lang_1047941
  load8_lang_1047942 := h.load8_lang_1047942
  load8_lang_1047943 := h.load8_lang_1047943
  load32_lang_1047944 := h.load32_lang_1047944
  load32_n41_0 := h.load32_n41_0
  load32_n41_2 := h.load32_n41_2
  load32_n43_29 := h.load32_n43_29
  load32_n46_0 := h.load32_n46_0
  load32_n49_0 := h.load32_n49_0
  load32_n49_1 := h.load32_n49_1
  layout94 := h.layout94
  loadVictimSize := h.loadVictimSize
  loadVictim := h.loadVictim
  loadNext := h.loadNext
  load32_n52_0 := h.load32_n52_0
  load32_n56_5 := h.load32_n56_5
  layout101 := h.layout101
  post := h.post

theorem locale (strict : Bool) (nan : NanChoice) (stdin : List UInt8)
    (late32 late41 late45 : CatLocale.Room) (mem : Mem)
    (h : Tail strict nan stdin late32 late41 late45 mem) :
    f105 (Wasi.host Coreutils.module nan strict) 93 (CatFound.found stdin) (argWorld stdin)
      1048384#32 0#32 1048432#32 1624688#32 3#32 = .ok [] ⟨mem,[.i32 1048384#32,.i32 0#32],prior stdin⟩ :=
  CatLocale.locale (inputs strict nan stdin late32 late41 late45 mem h) (CatLocale.initial stdin)

#print axioms formatCall
#print axioms lookupCall
#print axioms locale
end CatLocaleEarly
