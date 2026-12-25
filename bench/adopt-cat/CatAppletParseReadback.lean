/- Recover the cleanup call's seed and the later flag observations from
   the argument parser's checked final snapshot. Residual words denote
   the command constructor's earlier allocations, not parser effects. -/
import CatParseMatchesData
import CatAppletPostMatches
open Wasm2Lean CatHeapTrace CatStartupTrace CatAppletObservation
namespace CatAppletParseReadback
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option Elab.async false
set_option linter.all false

def residual : Snapshot := [(982720,0), (982732,0), (982744,0), (982792,0), (982796,4), (982804,0), (982816,0), (982820,4), (982824,0), (982828,4294967295), (982840,3), (982844,1658992), (982852,112), (982856,1668272), (982876,4294967295), (982900,4294967295), (982924,25), (982928,1624800), (982936,4294967295), (982948,4294967295), (982960,136), (982964,1669440), (1060380,1), (1060384,109), (1111408,0), (1111412,1), (1111416,1), (1624796,35), (1624828,35), (1624860,19), (1624876,51), (1624924,35), (1658988,19), (1659004,51), (1668140,19), (1668156,19), (1668160,1), (1668164,1), (1668172,83), (1668252,19), (1668268,131), (1668396,1043), (1669436,147), (1669580,115), (1669584,1668160), (1669588,1111408), (1669692,35), (1669724,51), (1669772,35), (1669804,35), (1669836,67), (1670972,51), (1671020,4947), (1671084,0), (1671096,0), (1671108,0), (1671120,0), (1671132,0), (1671144,0), (1671156,0), (1671168,0), (1671180,0), (1671192,0), (1671204,0), (1671216,1), (1671228,0), (1671232,4), (1671240,0), (1671252,4), (1671256,1668176), (1671264,4), (1671268,1669584), (1671272,1), (1671276,4294967295), (1671288,4294967295), (1671392,0), (1671404,0), (1671416,0), (1671428,0), (1671440,0), (1671452,0), (1671464,0), (1671476,0), (1671488,0), (1671500,0), (1671512,0), (1671536,0), (1671540,4), (1671560,0), (1671572,0), (1671576,4), (1671580,0), (1671584,18), (1671588,1624832), (1671700,0), (1671712,0), (1671724,0), (1671736,0), (1671748,0), (1671760,0), (1671772,0), (1671784,0), (1671796,0), (1671808,0), (1671820,0), (1671844,0), (1671848,4), (1671868,0), (1671880,0), (1671884,4), (1671888,0), (1671892,42), (1671896,1624880), (1672008,0), (1672020,0), (1672032,0), (1672044,0), (1672056,0), (1672068,0), (1672080,0), (1672092,0), (1672104,0), (1672116,0), (1672128,0), (1672152,0), (1672156,4), (1672176,0), (1672188,0), (1672192,4), (1672196,0), (1672200,17), (1672204,1670944), (1672316,0), (1672328,0), (1672340,0), (1672352,0), (1672364,0), (1672376,0), (1672388,0), (1672400,0), (1672412,0), (1672424,0), (1672436,0), (1672460,0), (1672464,4), (1672484,0), (1672496,0), (1672500,4), (1672504,0), (1672508,29), (1672512,1670976), (1672624,0), (1672636,0), (1672648,0), (1672660,0), (1672672,0), (1672684,0), (1672696,0), (1672708,0), (1672720,0), (1672732,0), (1672744,0), (1672768,0), (1672772,4), (1672792,0), (1672804,0), (1672808,4), (1672812,0), (1672816,23), (1672820,1669696), (1672932,0), (1672944,0), (1672956,0), (1672968,0), (1672980,0), (1672992,0), (1673004,0), (1673016,0), (1673028,0), (1673040,0), (1673052,0), (1673076,0), (1673080,4), (1673100,0), (1673112,0), (1673116,4), (1673120,0), (1673124,36), (1673128,1669728), (1673240,0), (1673252,0), (1673264,0), (1673276,0), (1673288,0), (1673300,0), (1673312,0), (1673324,0), (1673336,0), (1673348,0), (1673360,0), (1673384,0), (1673388,4), (1673408,0), (1673420,0), (1673424,4), (1673428,0), (1673432,17), (1673436,1669776), (1673548,0), (1673560,0), (1673572,0), (1673584,0), (1673596,0), (1673608,0), (1673620,0), (1673632,0), (1673644,0), (1673656,0), (1673668,0), (1673692,0), (1673696,4), (1673716,0), (1673728,0), (1673732,4), (1673736,0), (1673740,28), (1673744,1669808), (1673856,0), (1673868,0), (1673880,0), (1673892,0), (1673904,0), (1673916,0), (1673928,0), (1673940,0), (1673952,0), (1673964,0), (1673976,0), (1674000,0), (1674004,4), (1674024,0), (1674036,0), (1674040,4), (1674044,0), (1674048,54), (1674052,1669840), (1674164,0), (1674176,0), (1674188,0), (1674200,0), (1674212,0), (1674224,0), (1674236,0), (1674248,0), (1674260,0), (1674272,0), (1674284,0), (1674308,0), (1674312,4), (1674332,0), (1674344,0), (1674348,4), (1674352,0), (1674356,9), (1674360,1668256)]

def frees : Trace := .seq CatAppletFree.t816_1624688 CatAppletFree.t816_1669904

def after (m : Mem) : Mem := CatAppletFree.releasedArgs m

def bytesAfter : CatByteTrace.Model :=
  byteUpdate frees CatParseMatchesData.finalSnapshot.get

theorem bytes (m : Mem) (fit : 1703936 ≤ m.size)
    (h : CatByteTrace.Models m CatParseMatchesData.finalSnapshot.get) :
    CatByteTrace.Models (after m) bytesAfter :=
  traceByteSound frees m 1703936 _ fit h (by kernel_rfl)

theorem sizeAfter (m : Mem) : (after m).size = m.size := traceSize frees m

def allWord (p : Nat × Nat) : Bool :=
  decide (p.1 + 4 ≤ 1703936) &&
    (if residual.get p.1 = some p.2 then true
      else CatByteTrace.readLE bytesAfter p.1 4 == some p.2)

private theorem readWord (m : Mem) (fit : 1703936 ≤ m.size)
    (h : CatByteTrace.Models (after m) bytesAfter)
    (hr : Trace.Models (after m) residual.get)
    (a v : Nat) (aligned : a % 4 = 0) (hv : allWord (a,v) = true) :
    (after m).load32 a = some (BitVec.ofNat 32 v) := by
  simp only [allWord, Bool.and_eq_true, decide_eq_true_eq] at hv
  by_cases hr' : residual.get a = some v
  · exact hr.load a v aligned hr'
  · rw [if_neg hr', beq_iff_eq] at hv
    exact CatByteTrace.Width.read_ok .b32 _ a v (by rw [sizeAfter]; exact Nat.le_trans hv.1 fit)
      (CatByteTrace.readLE_ok h a 4 v hv.2)

-- Check the finite footprint. All nonresidual values come from the exact
-- byte model; the residual values must be supplied by the earlier calls.
private def seedChunk0 : Snapshot := [(982704,4294967295), (982720,0), (982732,0), (982744,0), (982756,16), (982760,1671024), (982764,13), (982768,26)]
private theorem seedCheck0 : seedChunk0.all (fun p => (p.1 % 4 == 0) && allWord p) = true := by kernel_rfl
private def seedChunk1 : Snapshot := [(982772,1670256), (982780,0), (982784,4), (982788,0), (982792,0), (982796,4), (982800,0), (982804,0)]
private theorem seedCheck1 : seedChunk1.all (fun p => (p.1 % 4 == 0) && allWord p) = true := by kernel_rfl
private def seedChunk2 : Snapshot := [(982816,0), (982820,4), (982824,0), (982828,4294967295), (982840,3), (982844,1658992), (982852,112), (982856,1668272)]
private theorem seedCheck2 : seedChunk2.all (fun p => (p.1 % 4 == 0) && allWord p) = true := by kernel_rfl
private def seedChunk3 : Snapshot := [(982864,4294967295), (982876,4294967295), (982888,4294967295), (982900,4294967295), (982912,4294967295), (982924,25), (982928,1624800), (982936,4294967295)]
private theorem seedCheck3 : seedChunk3.all (fun p => (p.1 % 4 == 0) && allWord p) = true := by kernel_rfl
private def seedChunk4 : Snapshot := [(982948,4294967295), (982960,136), (982964,1669440), (1111408,0), (1111412,1), (1111416,1), (1624160,4), (1624164,0)]
private theorem seedCheck4 : seedChunk4.all (fun p => (p.1 % 4 == 0) && allWord p) = true := by kernel_rfl
private def seedChunk5 : Snapshot := [(1624176,1624656), (1624180,0), (1624184,1680920), (1624192,4294967285), (1624224,1669896), (1624796,35), (1624828,35), (1624860,19)]
private theorem seedCheck5 : seedChunk5.all (fun p => (p.1 % 4 == 0) && allWord p) = true := by kernel_rfl
private def seedChunk6 : Snapshot := [(1624876,51), (1624924,35), (1657980,35), (1658012,51), (1658988,19), (1659004,51), (1668140,19), (1668156,19)]
private theorem seedCheck6 : seedChunk6.all (fun p => (p.1 % 4 == 0) && allWord p) = true := by kernel_rfl
private def seedChunk7 : Snapshot := [(1668160,1), (1668164,1), (1668172,83), (1668252,19), (1668268,131), (1668396,1043), (1669436,147), (1669580,115)]
private theorem seedCheck7 : seedChunk7.all (fun p => (p.1 % 4 == 0) && allWord p) = true := by kernel_rfl
private def seedChunk8 : Snapshot := [(1669584,1668160), (1669588,1111408), (1669692,35), (1669724,51), (1669772,35), (1669804,35), (1669836,67), (1669900,17)]
private theorem seedCheck8 : seedChunk8.all (fun p => (p.1 % 4 == 0) && allWord p) = true := by kernel_rfl
private def seedChunk9 : Snapshot := [(1669904,1624680), (1669916,18), (1669932,19), (1669948,19), (1669964,19), (1669980,19), (1669996,19), (1670012,19)]
private theorem seedCheck9 : seedChunk9.all (fun p => (p.1 % 4 == 0) && allWord p) = true := by kernel_rfl
private def seedChunk10 : Snapshot := [(1670028,19), (1670044,19), (1670060,19), (1670076,19), (1670092,19), (1670108,19), (1670124,19), (1670140,19)]
private theorem seedCheck10 : seedChunk10.all (fun p => (p.1 % 4 == 0) && allWord p) = true := by kernel_rfl
private def seedChunk11 : Snapshot := [(1670156,19), (1670172,19), (1670188,19), (1670204,19), (1670220,19), (1670236,19), (1670252,435), (1670684,17)]
private theorem seedCheck11 : seedChunk11.all (fun p => (p.1 % 4 == 0) && allWord p) = true := by kernel_rfl
private def seedChunk12 : Snapshot := [(1670688,1624216), (1670692,1624680), (1670940,35), (1670972,51), (1671020,4947), (1671064,2), (1671084,0), (1671096,0)]
private theorem seedCheck12 : seedChunk12.all (fun p => (p.1 % 4 == 0) && allWord p) = true := by kernel_rfl
private def seedChunk13 : Snapshot := [(1671108,0), (1671120,0), (1671132,0), (1671144,0), (1671156,0), (1671168,0), (1671180,0), (1671192,0)]
private theorem seedCheck13 : seedChunk13.all (fun p => (p.1 % 4 == 0) && allWord p) = true := by kernel_rfl
private def seedChunk14 : Snapshot := [(1671204,0), (1671216,1), (1671220,1668144), (1671228,0), (1671232,4), (1671236,0), (1671240,0), (1671252,4)]
private theorem seedCheck14 : seedChunk14.all (fun p => (p.1 % 4 == 0) && allWord p) = true := by kernel_rfl
private def seedChunk15 : Snapshot := [(1671256,1668176), (1671264,4), (1671268,1669584), (1671272,1), (1671276,4294967295), (1671288,4294967295), (1671372,0), (1671392,0)]
private theorem seedCheck15 : seedChunk15.all (fun p => (p.1 % 4 == 0) && allWord p) = true := by kernel_rfl
private def seedChunk16 : Snapshot := [(1671404,0), (1671416,0), (1671428,0), (1671440,0), (1671452,0), (1671464,0), (1671476,0), (1671488,0)]
private theorem seedCheck16 : seedChunk16.all (fun p => (p.1 % 4 == 0) && allWord p) = true := by kernel_rfl
private def seedChunk17 : Snapshot := [(1671500,0), (1671512,0), (1671524,1), (1671528,1669936), (1671536,0), (1671540,4), (1671544,0), (1671548,1)]
private theorem seedCheck17 : seedChunk17.all (fun p => (p.1 % 4 == 0) && allWord p) = true := by kernel_rfl
private def seedChunk18 : Snapshot := [(1671552,1669952), (1671560,0), (1671572,0), (1671576,4), (1671580,0), (1671584,18), (1671588,1624832), (1671596,4294967295)]
private theorem seedCheck18 : seedChunk18.all (fun p => (p.1 % 4 == 0) && allWord p) = true := by kernel_rfl
private def seedChunk19 : Snapshot := [(1671680,0), (1671700,0), (1671712,0), (1671724,0), (1671736,0), (1671748,0), (1671760,0), (1671772,0)]
private theorem seedCheck19 : seedChunk19.all (fun p => (p.1 % 4 == 0) && allWord p) = true := by kernel_rfl
private def seedChunk20 : Snapshot := [(1671784,0), (1671796,0), (1671808,0), (1671820,0), (1671832,1), (1671836,1669968), (1671844,0), (1671848,4)]
private theorem seedCheck20 : seedChunk20.all (fun p => (p.1 % 4 == 0) && allWord p) = true := by kernel_rfl
private def seedChunk21 : Snapshot := [(1671852,0), (1671856,1), (1671860,1669984), (1671868,0), (1671880,0), (1671884,4), (1671888,0), (1671892,42)]
private theorem seedCheck21 : seedChunk21.all (fun p => (p.1 % 4 == 0) && allWord p) = true := by kernel_rfl
private def seedChunk22 : Snapshot := [(1671896,1624880), (1671904,4294967295), (1671988,0), (1672008,0), (1672020,0), (1672032,0), (1672044,0), (1672056,0)]
private theorem seedCheck22 : seedChunk22.all (fun p => (p.1 % 4 == 0) && allWord p) = true := by kernel_rfl
private def seedChunk23 : Snapshot := [(1672068,0), (1672080,0), (1672092,0), (1672104,0), (1672116,0), (1672128,0), (1672140,1), (1672144,1670000)]
private theorem seedCheck23 : seedChunk23.all (fun p => (p.1 % 4 == 0) && allWord p) = true := by kernel_rfl
private def seedChunk24 : Snapshot := [(1672152,0), (1672156,4), (1672160,0), (1672164,1), (1672168,1670016), (1672176,0), (1672188,0), (1672192,4)]
private theorem seedCheck24 : seedChunk24.all (fun p => (p.1 % 4 == 0) && allWord p) = true := by kernel_rfl
private def seedChunk25 : Snapshot := [(1672196,0), (1672200,17), (1672204,1670944), (1672212,4294967295), (1672296,0), (1672316,0), (1672328,0), (1672340,0)]
private theorem seedCheck25 : seedChunk25.all (fun p => (p.1 % 4 == 0) && allWord p) = true := by kernel_rfl
private def seedChunk26 : Snapshot := [(1672352,0), (1672364,0), (1672376,0), (1672388,0), (1672400,0), (1672412,0), (1672424,0), (1672436,0)]
private theorem seedCheck26 : seedChunk26.all (fun p => (p.1 % 4 == 0) && allWord p) = true := by kernel_rfl
private def seedChunk27 : Snapshot := [(1672448,1), (1672452,1670032), (1672460,0), (1672464,4), (1672468,0), (1672472,1), (1672476,1670048), (1672484,0)]
private theorem seedCheck27 : seedChunk27.all (fun p => (p.1 % 4 == 0) && allWord p) = true := by kernel_rfl
private def seedChunk28 : Snapshot := [(1672496,0), (1672500,4), (1672504,0), (1672508,29), (1672512,1670976), (1672520,4294967295), (1672604,0), (1672624,0)]
private theorem seedCheck28 : seedChunk28.all (fun p => (p.1 % 4 == 0) && allWord p) = true := by kernel_rfl
private def seedChunk29 : Snapshot := [(1672636,0), (1672648,0), (1672660,0), (1672672,0), (1672684,0), (1672696,0), (1672708,0), (1672720,0)]
private theorem seedCheck29 : seedChunk29.all (fun p => (p.1 % 4 == 0) && allWord p) = true := by kernel_rfl
private def seedChunk30 : Snapshot := [(1672732,0), (1672744,0), (1672756,1), (1672760,1670064), (1672768,0), (1672772,4), (1672776,0), (1672780,1)]
private theorem seedCheck30 : seedChunk30.all (fun p => (p.1 % 4 == 0) && allWord p) = true := by kernel_rfl
private def seedChunk31 : Snapshot := [(1672784,1670080), (1672792,0), (1672804,0), (1672808,4), (1672812,0), (1672816,23), (1672820,1669696), (1672828,4294967295)]
private theorem seedCheck31 : seedChunk31.all (fun p => (p.1 % 4 == 0) && allWord p) = true := by kernel_rfl
private def seedChunk32 : Snapshot := [(1672912,0), (1672932,0), (1672944,0), (1672956,0), (1672968,0), (1672980,0), (1672992,0), (1673004,0)]
private theorem seedCheck32 : seedChunk32.all (fun p => (p.1 % 4 == 0) && allWord p) = true := by kernel_rfl
private def seedChunk33 : Snapshot := [(1673016,0), (1673028,0), (1673040,0), (1673052,0), (1673064,1), (1673068,1670096), (1673076,0), (1673080,4)]
private theorem seedCheck33 : seedChunk33.all (fun p => (p.1 % 4 == 0) && allWord p) = true := by kernel_rfl
private def seedChunk34 : Snapshot := [(1673084,0), (1673088,1), (1673092,1670112), (1673100,0), (1673112,0), (1673116,4), (1673120,0), (1673124,36)]
private theorem seedCheck34 : seedChunk34.all (fun p => (p.1 % 4 == 0) && allWord p) = true := by kernel_rfl
private def seedChunk35 : Snapshot := [(1673128,1669728), (1673136,4294967295), (1673220,0), (1673240,0), (1673252,0), (1673264,0), (1673276,0), (1673288,0)]
private theorem seedCheck35 : seedChunk35.all (fun p => (p.1 % 4 == 0) && allWord p) = true := by kernel_rfl
private def seedChunk36 : Snapshot := [(1673300,0), (1673312,0), (1673324,0), (1673336,0), (1673348,0), (1673360,0), (1673372,1), (1673376,1670128)]
private theorem seedCheck36 : seedChunk36.all (fun p => (p.1 % 4 == 0) && allWord p) = true := by kernel_rfl
private def seedChunk37 : Snapshot := [(1673384,0), (1673388,4), (1673392,0), (1673396,1), (1673400,1670144), (1673408,0), (1673420,0), (1673424,4)]
private theorem seedCheck37 : seedChunk37.all (fun p => (p.1 % 4 == 0) && allWord p) = true := by kernel_rfl
private def seedChunk38 : Snapshot := [(1673428,0), (1673432,17), (1673436,1669776), (1673444,4294967295), (1673528,0), (1673548,0), (1673560,0), (1673572,0)]
private theorem seedCheck38 : seedChunk38.all (fun p => (p.1 % 4 == 0) && allWord p) = true := by kernel_rfl
private def seedChunk39 : Snapshot := [(1673584,0), (1673596,0), (1673608,0), (1673620,0), (1673632,0), (1673644,0), (1673656,0), (1673668,0)]
private theorem seedCheck39 : seedChunk39.all (fun p => (p.1 % 4 == 0) && allWord p) = true := by kernel_rfl
private def seedChunk40 : Snapshot := [(1673680,1), (1673684,1670160), (1673692,0), (1673696,4), (1673700,0), (1673704,1), (1673708,1670176), (1673716,0)]
private theorem seedCheck40 : seedChunk40.all (fun p => (p.1 % 4 == 0) && allWord p) = true := by kernel_rfl
private def seedChunk41 : Snapshot := [(1673728,0), (1673732,4), (1673736,0), (1673740,28), (1673744,1669808), (1673752,4294967295), (1673836,0), (1673856,0)]
private theorem seedCheck41 : seedChunk41.all (fun p => (p.1 % 4 == 0) && allWord p) = true := by kernel_rfl
private def seedChunk42 : Snapshot := [(1673868,0), (1673880,0), (1673892,0), (1673904,0), (1673916,0), (1673928,0), (1673940,0), (1673952,0)]
private theorem seedCheck42 : seedChunk42.all (fun p => (p.1 % 4 == 0) && allWord p) = true := by kernel_rfl
private def seedChunk43 : Snapshot := [(1673964,0), (1673976,0), (1673988,1), (1673992,1670192), (1674000,0), (1674004,4), (1674008,0), (1674012,1)]
private theorem seedCheck43 : seedChunk43.all (fun p => (p.1 % 4 == 0) && allWord p) = true := by kernel_rfl
private def seedChunk44 : Snapshot := [(1674016,1670208), (1674024,0), (1674036,0), (1674040,4), (1674044,0), (1674048,54), (1674052,1669840), (1674060,4294967295)]
private theorem seedCheck44 : seedChunk44.all (fun p => (p.1 % 4 == 0) && allWord p) = true := by kernel_rfl
private def seedChunk45 : Snapshot := [(1674144,0), (1674164,0), (1674176,0), (1674188,0), (1674200,0), (1674212,0), (1674224,0), (1674236,0)]
private theorem seedCheck45 : seedChunk45.all (fun p => (p.1 % 4 == 0) && allWord p) = true := by kernel_rfl
private def seedChunk46 : Snapshot := [(1674248,0), (1674260,0), (1674272,0), (1674284,0), (1674296,1), (1674300,1670224), (1674308,0), (1674312,4)]
private theorem seedCheck46 : seedChunk46.all (fun p => (p.1 % 4 == 0) && allWord p) = true := by kernel_rfl
private def seedChunk47 : Snapshot := [(1674316,0), (1674320,1), (1674324,1670240), (1674332,0), (1674344,0), (1674348,4), (1674352,0), (1674356,9)]
private theorem seedCheck47 : seedChunk47.all (fun p => (p.1 % 4 == 0) && allWord p) = true := by kernel_rfl
private def seedChunk48 : Snapshot := [(1674360,1668256), (1674368,4294967295), (1674452,1), (1674472,0), (1674484,0), (1674496,0), (1674508,0), (1674520,0)]
private theorem seedCheck48 : seedChunk48.all (fun p => (p.1 % 4 == 0) && allWord p) = true := by kernel_rfl
private def seedChunk49 : Snapshot := [(1674532,0), (1674544,0), (1674556,0), (1674568,0), (1674580,0), (1674592,0), (1674604,0), (1674616,0)]
private theorem seedCheck49 : seedChunk49.all (fun p => (p.1 % 4 == 0) && allWord p) = true := by kernel_rfl
private def seedChunk50 : Snapshot := [(1674620,4), (1674624,0), (1674628,0), (1674640,0), (1674652,0), (1674656,4), (1674660,0), (1674664,10)]
private theorem seedCheck50 : seedChunk50.all (fun p => (p.1 % 4 == 0) && allWord p) = true := by kernel_rfl
private def seedChunk51 : Snapshot := [(1674668,1669920), (1674676,4294967295), (1674760,1), (1674780,0), (1674792,0), (1674804,0), (1674816,0), (1674828,0)]
private theorem seedCheck51 : seedChunk51.all (fun p => (p.1 % 4 == 0) && allWord p) = true := by kernel_rfl
private def seedChunk52 : Snapshot := [(1674840,0), (1674852,0), (1674864,0), (1674876,0), (1674888,0), (1674900,0), (1674912,0), (1674924,0)]
private theorem seedCheck52 : seedChunk52.all (fun p => (p.1 % 4 == 0) && allWord p) = true := by kernel_rfl
private def seedChunk53 : Snapshot := [(1674928,4), (1674932,0), (1674936,0), (1674948,0), (1674960,0), (1674964,4), (1674968,0), (1674972,13)]
private theorem seedCheck53 : seedChunk53.all (fun p => (p.1 % 4 == 0) && allWord p) = true := by kernel_rfl
private def seedChunk54 : Snapshot := [(1674976,1657984), (1674984,4294967295), (1675964,67)]
private theorem seedCheck54 : seedChunk54.all (fun p => (p.1 % 4 == 0) && allWord p) = true := by kernel_rfl
private theorem seedChunks : CatDropMatchesData.snapshot0 = (seedChunk0 ++ seedChunk1 ++ seedChunk2 ++ seedChunk3 ++ seedChunk4 ++ seedChunk5 ++ seedChunk6 ++ seedChunk7 ++ seedChunk8 ++ seedChunk9 ++ seedChunk10 ++ seedChunk11 ++ seedChunk12 ++ seedChunk13 ++ seedChunk14 ++ seedChunk15 ++ seedChunk16 ++ seedChunk17 ++ seedChunk18 ++ seedChunk19 ++ seedChunk20 ++ seedChunk21 ++ seedChunk22 ++ seedChunk23 ++ seedChunk24 ++ seedChunk25 ++ seedChunk26 ++ seedChunk27 ++ seedChunk28 ++ seedChunk29 ++ seedChunk30 ++ seedChunk31 ++ seedChunk32 ++ seedChunk33 ++ seedChunk34 ++ seedChunk35 ++ seedChunk36 ++ seedChunk37 ++ seedChunk38 ++ seedChunk39 ++ seedChunk40 ++ seedChunk41 ++ seedChunk42 ++ seedChunk43 ++ seedChunk44 ++ seedChunk45 ++ seedChunk46 ++ seedChunk47 ++ seedChunk48 ++ seedChunk49 ++ seedChunk50 ++ seedChunk51 ++ seedChunk52 ++ seedChunk53 ++ seedChunk54) := by kernel_rfl
private theorem seedCheck : CatDropMatchesData.snapshot0.all (fun p => (p.1 % 4 == 0) && allWord p) = true := by
  rw [seedChunks]
  simp only [List.all_append, seedCheck0, seedCheck1, seedCheck2, seedCheck3, seedCheck4, seedCheck5, seedCheck6, seedCheck7, seedCheck8, seedCheck9, seedCheck10, seedCheck11, seedCheck12, seedCheck13, seedCheck14, seedCheck15, seedCheck16, seedCheck17, seedCheck18, seedCheck19, seedCheck20, seedCheck21, seedCheck22, seedCheck23, seedCheck24, seedCheck25, seedCheck26, seedCheck27, seedCheck28, seedCheck29, seedCheck30, seedCheck31, seedCheck32, seedCheck33, seedCheck34, seedCheck35, seedCheck36, seedCheck37, seedCheck38, seedCheck39, seedCheck40, seedCheck41, seedCheck42, seedCheck43, seedCheck44, seedCheck45, seedCheck46, seedCheck47, seedCheck48, seedCheck49, seedCheck50, seedCheck51, seedCheck52, seedCheck53, seedCheck54, Bool.and_self]

private def extraChunk0 : Snapshot := [(982432,16), (982436,1679296), (982440,11), (982444,16), (982448,1679440), (982452,11), (982456,0), (1060228,168611617)]
private theorem extraCheck0 : extraChunk0.all (fun p => (p.1 % 4 == 0) && allWord p) = true := by kernel_rfl
private def extraChunk1 : Snapshot := [(1060232,326711319), (1060236,2648221438), (1060240,940130817), (1060340,1381155674), (1060344,3904275311), (1060348,476359815), (1060352,372940204), (1060380,1)]
private theorem extraCheck1 : extraChunk1.all (fun p => (p.1 % 4 == 0) && allWord p) = true := by kernel_rfl
private def extraChunk2 : Snapshot := [(1060384,109), (1111800,1768322149), (1111804,1970169196), (1111828,1869116277), (1111832,1852124535), (1111836,1752396644), (1111840,1949136751), (1624168,0)]
private theorem extraCheck2 : extraChunk2.all (fun p => (p.1 % 4 == 0) && allWord p) = true := by kernel_rfl
private def extraChunk3 : Snapshot := [(1624172,22960), (1670772,1676224), (1670776,1), (1670924,1670896), (1670928,1), (1675972,1676112), (1675976,1), (1676104,940130816)]
private theorem extraCheck3 : extraChunk3.all (fun p => (p.1 % 4 == 0) && allWord p) = true := by kernel_rfl
private def extraChunk4 : Snapshot := [(1676112,1676096), (1676116,1060372), (1676224,1670912), (1676228,1060356), (1676452,1676592), (1676456,1), (1676592,1676576), (1676596,1060372)]
private theorem extraCheck4 : extraChunk4.all (fun p => (p.1 % 4 == 0) && allWord p) = true := by kernel_rfl
private def extraChunk5 : Snapshot := [(1676820,1676960), (1676824,1), (1676960,1676944), (1676964,1060372), (1677188,1677328), (1677192,1), (1677328,1677312), (1677332,1060372)]
private theorem extraCheck5 : extraChunk5.all (fun p => (p.1 % 4 == 0) && allWord p) = true := by kernel_rfl
private def extraChunk6 : Snapshot := [(1677556,1677696), (1677560,1), (1677688,0), (1677696,1677680), (1677700,1060372), (1677924,1680416), (1677928,1), (1678056,168611584)]
private theorem extraCheck6 : extraChunk6.all (fun p => (p.1 % 4 == 0) && allWord p) = true := by kernel_rfl
private def extraChunk7 : Snapshot := [(1678196,1678336), (1678200,1), (1678336,1678320), (1678340,1060372), (1678564,1678704), (1678568,1), (1678704,1678688), (1678708,1060372)]
private theorem extraCheck7 : extraChunk7.all (fun p => (p.1 % 4 == 0) && allWord p) = true := by kernel_rfl
private def extraChunk8 : Snapshot := [(1678932,1679072), (1678936,1), (1679072,1679056), (1679076,1060372), (1679296,1111802), (1679300,4), (1679304,1111812), (1679308,8)]
private theorem extraCheck8 : extraChunk8.all (fun p => (p.1 % 4 == 0) && allWord p) = true := by kernel_rfl
private def extraChunk9 : Snapshot := [(1679312,1111769), (1679316,15), (1679320,1111800), (1679324,1), (1679328,1111829), (1679332,9), (1679336,1111806), (1679340,6)]
private theorem extraCheck9 : extraChunk9.all (fun p => (p.1 % 4 == 0) && allWord p) = true := by kernel_rfl
private def extraChunk10 : Snapshot := [(1679344,1111756), (1679348,13), (1679352,1111801), (1679356,1), (1679360,1111838), (1679364,9), (1679368,1111784), (1679372,16)]
private theorem extraCheck10 : extraChunk10.all (fun p => (p.1 % 4 == 0) && allWord p) = true := by kernel_rfl
private def extraChunk11 : Snapshot := [(1679440,1), (1679444,1381155674), (1679448,3904275311), (1679452,476359815), (1679456,372940204), (1679476,1670768), (1679480,1), (1679500,1)]
private theorem extraCheck11 : extraChunk11.all (fun p => (p.1 % 4 == 0) && allWord p) = true := by kernel_rfl
private def extraChunk12 : Snapshot := [(1679504,168611617), (1679508,326711319), (1679512,2648221438), (1679516,940130817), (1679536,1676448), (1679540,1), (1679560,1), (1679564,168611617)]
private theorem extraCheck12 : extraChunk12.all (fun p => (p.1 % 4 == 0) && allWord p) = true := by kernel_rfl
private def extraChunk13 : Snapshot := [(1679568,326711319), (1679572,2648221438), (1679576,940130817), (1679596,1676816), (1679600,1), (1679620,1), (1679624,168611617), (1679628,326711319)]
private theorem extraCheck13 : extraChunk13.all (fun p => (p.1 % 4 == 0) && allWord p) = true := by kernel_rfl
private def extraChunk14 : Snapshot := [(1679632,2648221438), (1679636,940130817), (1679656,1677184), (1679660,1), (1679680,1), (1679684,168611617), (1679688,326711319), (1679692,2648221438)]
private theorem extraCheck14 : extraChunk14.all (fun p => (p.1 % 4 == 0) && allWord p) = true := by kernel_rfl
private def extraChunk15 : Snapshot := [(1679696,940130817), (1679716,1675968), (1679720,1), (1679740,1), (1679744,168611617), (1679748,326711319), (1679752,2648221438), (1679756,940130817)]
private theorem extraCheck15 : extraChunk15.all (fun p => (p.1 % 4 == 0) && allWord p) = true := by kernel_rfl
private def extraChunk16 : Snapshot := [(1679776,1678192), (1679780,1), (1679800,1), (1679804,168611617), (1679808,326711319), (1679812,2648221438), (1679816,940130817), (1679836,1678560)]
private theorem extraCheck16 : extraChunk16.all (fun p => (p.1 % 4 == 0) && allWord p) = true := by kernel_rfl
private def extraChunk17 : Snapshot := [(1679840,1), (1679860,1), (1679864,168611617), (1679868,326711319), (1679872,2648221438), (1679876,940130817), (1679896,1678928), (1679900,1)]
private theorem extraCheck17 : extraChunk17.all (fun p => (p.1 % 4 == 0) && allWord p) = true := by kernel_rfl
private def extraChunk18 : Snapshot := [(1679920,1), (1679924,168611617), (1679928,326711319), (1679932,2648221438), (1679936,940130817), (1679956,1677552), (1679960,1), (1679980,1)]
private theorem extraCheck18 : extraChunk18.all (fun p => (p.1 % 4 == 0) && allWord p) = true := by kernel_rfl
private def extraChunk19 : Snapshot := [(1679984,168611617), (1679988,326711319), (1679992,2648221438), (1679996,940130817), (1680016,1677920), (1680020,1), (1680416,1678048), (1680420,1060372)]
private theorem extraCheck19 : extraChunk19.all (fun p => (p.1 % 4 == 0) && allWord p) = true := by kernel_rfl
private theorem extraChunks : CatAppletPostMatches.extra = (extraChunk0 ++ extraChunk1 ++ extraChunk2 ++ extraChunk3 ++ extraChunk4 ++ extraChunk5 ++ extraChunk6 ++ extraChunk7 ++ extraChunk8 ++ extraChunk9 ++ extraChunk10 ++ extraChunk11 ++ extraChunk12 ++ extraChunk13 ++ extraChunk14 ++ extraChunk15 ++ extraChunk16 ++ extraChunk17 ++ extraChunk18 ++ extraChunk19) := by kernel_rfl
private theorem extraCheck : CatAppletPostMatches.extra.all (fun p => (p.1 % 4 == 0) && allWord p) = true := by
  rw [extraChunks]
  simp only [List.all_append, extraCheck0, extraCheck1, extraCheck2, extraCheck3, extraCheck4, extraCheck5, extraCheck6, extraCheck7, extraCheck8, extraCheck9, extraCheck10, extraCheck11, extraCheck12, extraCheck13, extraCheck14, extraCheck15, extraCheck16, extraCheck17, extraCheck18, extraCheck19, Bool.and_self]

private theorem wordModels (m : Mem) (fit : 1703936 ≤ m.size)
    (h : CatByteTrace.Models m CatParseMatchesData.finalSnapshot.get)
    (hr : Trace.Models (after m) residual.get)
    (s : Snapshot) (ok : s.all (fun p => (p.1 % 4 == 0) && allWord p) = true) :
    Trace.Models (after m) s.get := by
  refine modelsOfWords s _ (by rw [sizeAfter]; omega) ?_
  intro a v hmem
  have hc := List.all_eq_true.mp ok (a,v) hmem
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  exact readWord m fit (bytes m fit h) hr a v hc.1 hc.2

theorem seed (m : Mem) (fit : 1703936 ≤ m.size)
    (h : CatByteTrace.Models m CatParseMatchesData.finalSnapshot.get)
    (hr : Trace.Models (after m) residual.get) :
    Trace.Models (after m) CatDropMatchesData.seed :=
  wordModels m fit h hr _ seedCheck

theorem extra (m : Mem) (fit : 1703936 ≤ m.size)
    (h : CatByteTrace.Models m CatParseMatchesData.finalSnapshot.get)
    (hr : Trace.Models (after m) residual.get) :
    CatAppletPostMatches.Extra (after m) := by
  have hb := bytes m fit h
  refine ⟨wordModels m fit h hr _ extraCheck, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have eq := hb 1676584 0 (by kernel_rfl)
    exact UInt8.toNat_inj.mp eq
  · have eq := hb 1676952 0 (by kernel_rfl)
    exact UInt8.toNat_inj.mp eq
  · have eq := hb 1677320 0 (by kernel_rfl)
    exact UInt8.toNat_inj.mp eq
  · have eq := hb 1678328 0 (by kernel_rfl)
    exact UInt8.toNat_inj.mp eq
  · have eq := hb 1678696 0 (by kernel_rfl)
    exact UInt8.toNat_inj.mp eq
  · have eq := hb 1679064 0 (by kernel_rfl)
    exact UInt8.toNat_inj.mp eq

theorem layout (m : Mem) (fit : 1703936 ≤ m.size)
    (h : CatByteTrace.Models m CatParseMatchesData.finalSnapshot.get)
    (hr : Trace.Models (after m) residual.get) :
    CatAppletFlags.Layout (CatAppletPrefix.argMatches (CatAppletPostMatches.after (after m))) :=
  CatAppletPostMatches.layout _ (seed m fit h hr) (extra m fit h hr)

#print axioms seed
#print axioms extra
#print axioms layout
end CatAppletParseReadback
