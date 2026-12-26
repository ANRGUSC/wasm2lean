/- The input footprint of the exact locale construction. -/
import CatParseActual
import CatByteTrace
import CatZeroFound
import CatFoundName

open Wasm2Lean CatByteTrace CatParseMemory CatFormatTimeline
namespace CatLocale660Seed
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option Elab.async false
set_option linter.unusedSimpArgs false
attribute [local irreducible] Mem.writeN Mem.readN Mem.copied Mem.byte Mem.write32 Mem.write64 Mem.write16 Mem.write8

def before (stdin : List UInt8) := m44 (m11 stdin)

private theorem firstByte (m : Mem) (a : Nat) (away : a < 1624160 ∨ 1624720 ≤ a) :
    (CatLocaleFree.first m).byte a = m.byte a := (CatLocaleFree.first_frame m).byte a away

private theorem secondByte (m : Mem) (a : Nat) (away : a < 1624172 ∨ 1624928 ≤ a) :
    (CatLocaleFree.second m).byte a = m.byte a := (CatLocaleFree.second_frame m).byte a away

private theorem parseByte (m : Mem) (a : Nat)
    (away : (a < 1047768 ∨ 1047788 ≤ a) ∧ (a < 1048192 ∨ 1048216 ≤ a)) :
    (CatParse.after m).byte a = m.byte a := (CatParse.frame m).byte a away

private theorem copyByte (m : Mem) (fit : 1638400 ≤ m.size) (a : Nat)
    (away : a < 1624928 ∨ 1624933 ≤ a) : (m27 m).byte a = (m26 m).byte a := by
  have hfit : 1638400 ≤ (m26 m).size := by rw [CatParseMemory.size26]; exact fit
  rw [m27, Mem.byte_copied _ _ _ _ _ (by omega) (by omega), ite_eq_right (by omega)]

private theorem staticParser (m : Mem) (fit : 1638400 ≤ m.size) (a : Nat)
    (lo : 1048576 ≤ a) (hi : a < 1623402) : (m44 m).byte a = m.byte a := by
  simp (disch := omega) only [m44,m41,m40,m37,m36,m32,m31,m30,
    firstByte,secondByte,parseByte,copyByte m fit,m26,m25,m24,m12,
    CatLocaleAlloc.after13,CatLocaleAlloc.after26,CatLocaleSearch.after,CatLocaleSearch.prepared,
    Mem.byte_write32_of_disjoint,Mem.byte_write64_of_disjoint,Mem.byte_write16_of_disjoint,
    Mem.byte_write8_of_disjoint]

private theorem staticUntouched (i : Nat) (lo : 1048576 ≤ i) (hi : i < 1623402) : CatFormatData.t0.untouched i := by
  open CatFormatData in
  simp only [true_and, and_true, Nat.reduceAdd, Path.untouched, Width.bytes, t10s0, t10s1, t10s2, t10s3, t10s4, t10g0_2, t10g3_5, t10g2_5, t10g0_5, t10, t9s0, t9s1, t9s2, t9s3, t9s4, t9s5, t9g1_3, t9g0_3, t9g4_6, t9g3_6, t9g0_6, t9, t8s0, t8s1, t8s2, t8g1_3, t8g0_3, t8, t7s0, t7s1, t7s2, t7g1_3, t7g0_3, t7, t6s0, t6s1, t6s2, t6g1_3, t6g0_3, t6, t5s0, t5s1, t5s2, t5g1_3, t5g0_3, t5, t4s0, t4s1, t4s2, t4s3, t4g0_2, t4g2_4, t4g0_4, t4, t3s0, t3s1, t3s2, t3s3, t3s4, t3s5, t3s6, t3s7, t3s8, t3s9, t3g0_2, t3g3_5, t3g2_5, t3g0_5, t3g5_7, t3g8_10, t3g7_10, t3g5_10, t3g0_10, t3, t2s0, t2s1, t2s2, t2s3, t2s4, t2s5, t2s6, t2g1_3, t2g0_3, t2g3_5, t2g5_7, t2g3_7, t2g0_7, t2, t1s0, t1, t0s0, t0s1, t0s2, t0s3, t0s4, t0s5, t0s6, t0s7, t0s8, t0s9, t0s10, t0s11, t0s12, t0g1_3, t0g0_3, t0g4_6, t0g3_6, t0g0_6, t0g7_9, t0g6_9, t0g9_11, t0g11_13, t0g9_13, t0g6_13, t0g0_13, t0]
  repeat' apply And.intro
  all_goals omega

theorem staticImage (stdin : List UInt8) (a v : Nat)
    (lo : 1048576 ≤ a) (hi : a < 1623402)
    (raw : Coreutils.file.slx (551134+(a-1048576)) (551134+(a-1048576)+1) [] = [v]) :
    (before stdin).byte a = UInt8.ofNat v := by
  rw [before, staticParser _ (CatParseActual.fit stdin) _ lo hi]
  change (CatEnvironment.after (m10 stdin)).byte a = _
  have eq := CatEnvironmentResult.frame (m10 stdin) (by rw [CatFormatTimeline.size10]; exact Nat.le_refl _)
  rw [eq.byte a (by unfold CatEnvironmentResult.region; omega)]
  simp (disch := omega) only [m10,m9,m8,Mem.byte_write32_of_disjoint,Mem.byte_write64_of_disjoint]
  rw [m7, CatByteTrace.Path.preserve _ _ _ (staticUntouched a lo hi)]
  simp (disch := omega) only [m6,CatFormatSeed.before,Mem.byte_write32_of_disjoint,Mem.byte_write64_of_disjoint]
  rw [(CatFound.readOnly stdin).byte a (by unfold CatReadOnly.region; omega)]
  exact CatImage.byte _ _ _ lo hi raw

private theorem singletonOfChunk (f : Decode.File) (a n i v : Nat)
    (fit : a+n ≤ f.len) (hi : i<n)
    (value : (f.slx a (a+n) [])[i]? = some v) :
    f.slx (a+i) (a+i+1) [] = [v] := by
  have len : (f.sl (a+i) (a+i+1) []).length = 1 := by
    rw [Decode.File.sl_length _ _ _ (by omega) (by omega)]; omega
  let mid := f.sl (a+i) (a+i+1) []
  have ml : mid.length = 1 := len
  have first : (f.sl a (a+i) []).length = i := by
    rw [Decode.File.sl_length _ _ _ (by omega) (by omega)]; omega
  rw [Decode.File.slx_eq _ _ _ _ (by omega) fit,
    Decode.File.sl_split _ _ (a+i) _ _ (by omega) (by omega),
    Decode.File.sl_split _ (a+i) (a+i+1) _ _ (by omega) (by omega),
    Decode.File.sl_app _ a (a+i), Decode.File.sl_app _ (a+i) (a+i+1),
    List.getElem?_append_right (by omega), first,Nat.sub_self] at value
  change (mid ++ f.sl (a+i+1) (a+n) [])[0]? = _ at value
  rw [List.getElem?_append_left (by omega)] at value
  rw [Decode.File.slx_eq _ _ _ _ (by omega) (by omega)]
  change mid = _
  obtain ⟨x, e⟩ := List.length_eq_one_iff.mp ml
  rw [e] at value ⊢
  simp only [List.getElem?_cons_zero, Option.some.injEq] at value
  rw [value]

theorem consModel (m : Mem) (a n v : Nat) (xs : Snapshot)
    (h : ∀ i, i < n → (m.byte (a+i)).toNat = v / 256^i % 256)
    (rest : Models m xs.get) : Models m (Snapshot.get ((a,n,v)::xs)) := by
  intro j x e
  by_cases inside : a ≤ j ∧ j < a+n
  · simp only [Snapshot.get,put,ite_eq_left inside,Option.some.injEq] at e
    rw [←e,Nat.mod_mod]
    have q := h (j-a) (by omega)
    rw [show a+(j-a)=j by omega] at q
    exact q
  · simp only [Snapshot.get,put,ite_eq_right inside] at e
    exact rest _ _ e

theorem imageChunk (stdin : List UInt8) (a n v : Nat)
    (lo : 1048576 ≤ a) (hi : a+n ≤ 1623402)
    (raw : Coreutils.file.slx (551134+(a-1048576)) (551134+(a-1048576)+n) [] =
      (List.range n).map (fun i => v / 256^i % 256)) :
    ∀ i, i < n → ((before stdin).byte (a+i)).toNat = v / 256^i % 256 := by
  intro i lt
  have len : Coreutils.file.len = 1218610 := by kernel_rfl
  have b := singletonOfChunk Coreutils.file (551134+(a-1048576)) n i (v / 256^i % 256)
    (by omega) lt (by rw [raw]; simp [List.getElem?_map, List.getElem?_range, lt])
  rw [show 551134+(a-1048576)+i = 551134+(a+i-1048576) by omega] at b
  rw [staticImage stdin _ _ (by omega) (by omega) b, UInt8.toNat_ofNat',Nat.mod_mod]

def staticSeed : Snapshot := [(1048590,12,0xc03a6465646465626d6509), (1057626,25,0x6c74662e04c02f01c0006c74662e04c02f65726f63757507), (1059404,4,0x63), (1112592,16,0x10fa08), (1135171,128,0x752d6e6f6d6d6f630a706974203d207069742d6e6f6d6d6f630a726f727265203d20726f7272652d6e6f6d6d6f630a7364726f7720636972656e654720230a0a70616c6320796c74736f4d20230a73646e616d6d6f6320736c69747575206c6c612073736f726361206465726168732073676e69727473206e6f6d6d6f432023), (1135299,128,0x6d6d6f4320230a0a726f727265206574697277203d20726f7272652d65746972772d6e6f6d6d6f630a726f7272652064616572203d20726f7272652d646165722d6e6f6d6d6f630a6e6f6973726576203d206e6f69737265762d6e6f6d6d6f630a706c6568203d20706c65682d6e6f6d6d6f630a6567617355203d2065676173), (1135427,128,0x63657078656e752d726f7272652d70616c630a646e756f6620277d2067726124207b2720746e656d756772612064657463657078656e75203a7d2064726f775f726f72726524207b203d20746e656d756772612d64657463657078656e752d726f7272652d70616c630a736567617373656d20726f7272652070616c63206e6f), (1135555,128,0x6e6f697473656767757324207b27203a73747369786520746e656d756772612072616c696d69732061203a7d2064726f775f70697424207b203d20746e656d756772612d72616c696d69732d726f7272652d70616c630a746e656d756772612064657463657078656e75203d20656c706d69732d746e656d756772612d646574), (1135683,128,0x7b203d2065756c61762d64696c61766e692d726f7272652d70616c630a277d20646e616d6d6f635f70697424207b2720657375202c65756c6176206120736120277d2067726124207b272073736170206f74203a7d2064726f775f70697424207b203d2065756c61762d73612d737361702d726f7272652d70616c630a277d20), (1135811,128,0x6f662064657269757165722073692065756c61762061203a7d2064726f775f726f72726524207b203d2064657269757165722d65756c61762d726f7272652d70616c630a277d206e6f6974706f24207b2720726f6620277d2065756c617624207b272065756c61762064696c61766e69203a7d2064726f775f726f7272652420), (1135939,128,0x2073746e656d7567726120646572697571657220676e69776f6c6c6f6620656874203a7d2064726f775f726f72726524207b203d2073746e656d756772612d64657269757165722d676e697373696d2d726f7272652d70616c630a6465696c707075732073617720656e6f6e2074756220277d206e6f6974706f24207b272072), (1136067,128,0x616d6d6f6324207b2720797274202c6e6f6974616d726f666e692065726f6d20726f46203d206e6f69747365676775732d706c65682d726f7272652d70616c630a7365756c617620656c626973736f70203d207365756c61762d656c626973736f702d726f7272652d70616c630a3a64656469766f727020746f6e2065726577), (1136195,128,0x6820746e697250203d20706c65682d67616c662d706c65680a736e726574746170207478657420706c6568206e6f6d6d6f4320230a0a2e27706c65682d2d2720797274202c6e6f6974616d726f666e692065726f6d20726f46203d206e6f69747365676775732d706c65682d6e6f6d6d6f630a2e27706c65682d2d207d20646e), (1136323,128,0x7865746e6f6320726f727265206e6f6d6d6f4320230a0a656c79747320676e69746f757120746553203d20656c7974732d676e69746f75712d7465732d706c65680a0a6e6f6974616d726f666e69206e6f697372657620746e697250203d206e6f69737265762d67616c662d706c65680a6e6f6974616d726f666e6920706c65), (1136451,128,0x75732d6f6e2d726f7272650a79726f74636572696420726f20656c69662068637573206f4e203d20646e756f662d746f6e2d656c69662d726f7272650a6465696e6564206e6f697373696d726550203d206465696e65642d6e6f697373696d7265702d726f7272650a726f727265204f2f49203d206f692d726f7272650a7374), (1136579,128,0x7269642d612d73692d726f7272650a79726f7463657269642061207349203d20747865742d79726f7463657269642d612d73692d726f7272650a746e656d756772612064696c61766e49203d20746e656d756772612d64696c61766e692d726f7272650a737365636f72702068637573206f4e203d20737365636f72702d6863), (1136707,128,0x6361206e6f6d6d6f4320230a0a736b6e696c2063696c6f626d797320666f20736c6576656c20796e616d206f6f54203d20736c6576656c2d6b6e696c6d79732d796e616d2d6f6f742d726f7272650a7d20747865742d79726f7463657269642d612d73692d726f727265207b203a7d20656c696624207b203d2079726f746365), (1136835,128,0x616572203d20676e69646165722d6e6f697463610a676e697461657263203d20676e6974616572632d6e6f697463610a676e69766f6d6572203d20676e69766f6d65722d6e6f697463610a676e69766f6d203d20676e69766f6d2d6e6f697463610a676e6979706f63203d20676e6979706f632d6e6f697463610a736e6f6974), (1136963,128,0x756e696c65730a6d65747379732073696874206e6f2064656c62616e6520746f6e2073692078756e694c4553203d2064656c62616e652d746f6e2d726f7272652d78756e696c65730a736567617373656d20726f7272652078756e694c455320230a0a676e6974697277203d20676e69746972772d6e6f697463610a676e6964), (1137091,128,0x656874206576656972746572206f742064656c696166203d206572756c6961662d6c61766569727465722d747865746e6f632d726f7272652d78756e696c65730a7d20726f72726524207b203a656c696620656874206e65706f206f742064656c696166203d206572756c6961662d6e65706f2d656c69662d726f7272652d78), (1137219,128,0x3a277d20747865746e6f6324207b27206f7420747865746e6f63206e6f69746165726320656c696620746c756166656420746573206f742064656c696166203d206572756c6961662d7465732d747865746e6f632d726f7272652d78756e696c65730a7d20726f72726524207b203a747865746e6f6320797469727563657320), (1137347,128,0x7d20726f72726524207b203a277d20747865746e6f6324207b27206f7420747865746e6f63206e6f69746165726320656c696620746c756166656420746573206f742064656c696166203d206572756c6961662d6e6f69737265766e6f632d747865746e6f632d726f7272652d78756e696c65730a7d20726f72726524207b20), (1137475,128,0x20746f6e207369204b43414d53203d2064656c62616e652d746f6e2d726f7272652d6b63616d730a736567617373656d20726f727265204b43414d5320230a0a646574726f7070757320746f6e206e6f6974617265706f203d20646574726f707075732d746f6e2d6e6f6974617265706f2d726f7272652d78756e696c65730a), (1137603,128,0x61662d7465732d6c6562616c2d726f7272652d6b63616d730a7d20726f72726524207b203a747865746e6f6320797469727563657320746567206f742064656c696166203d206572756c6961662d6c61766569727465722d6c6562616c2d726f7272652d6b63616d730a6d65747379732073696874206e6f2064656c62616e65), (1137731,128,0x747865746e6f63207974697275636573206f6e203d207465732d6c6562616c2d6f6e2d726f7272652d6b63616d730a7d20726f72726524207b203a277d20747865746e6f6324207b27206f7420747865746e6f63206e6f69746165726320656c696620746c756166656420746573206f742064656c696166203d206572756c69), (1137859,128,0x65706f2d726f7272652d6c61737265766172742d656661730a65747962206c6c756e20736e6961746e6f632068746170203d206c6c756e2d736e6961746e6f632d687461702d726f7272652d6c61737265766172742d656661730a736567617373656d20726f727265206c6173726576617274206566615320230a0a74657320), (1137987,128,0x742d656661730a7d20656372756f7324207b203a7d206874617024207b2074617473206f742064656c696166203d2064656c6961662d746174732d726f7272652d6c61737265766172742d656661730a7d20656372756f7324207b203a7d206874617024207b206e65706f206f742064656c696166203d2064656c6961662d6e), (1138115,128,0x206f742064656c696166203d2064656c6961662d6b6e696c6e752d726f7272652d6c61737265766172742d656661730a7d20656372756f7324207b203a7d206874617024207b2079726f7463657269642064616572206f742064656c696166203d2064656c6961662d7269642d646165722d726f7272652d6c61737265766172), (1138243,128,0x727275633c203d2079726f7463657269642d746e65727275632d6c61737265766172742d656661730a726f747069726373656420656c69662064696c61766e69203d2064662d64696c61766e692d726f7272652d6c61737265766172742d656661730a7d20656372756f7324207b203a7d206874617024207b206b6e696c6e75), (1138371,128,0x5f6d75736b6365686324207b203d2064657474616d726f662d796c7265706f72702d6f6e2d6d75736b636568630a736567617373656d20646574616c65722d6d75736b6365686320230a0a3e79726f7463657269643c203d2079726f7463657269642d6c61737265766172742d656661730a3e79726f74636572696420746e65), (1138499,128,0x6d75736b636568630a64656966697265762073617720656c6966206f6e203a7d20656c69665f6d75736b6365686324207b203d2064656966697265762d656c69662d6f6e2d6d75736b636568630a646e756f662073656e696c206d75736b636568632064657474616d726f6620796c7265706f7270206f6e203a7d20656c6966), (1138627,128,0xa64657474616d726f6620796c7265706f72706d69206572612073656e696c207d20746e756f6324207b205d726568746f5b2a2020200a64657474616d726f6620796c7265706f72706d6920736920656e696c207d20746e756f6324207b205d315b202020200a3e2d20746e756f6324207b203d2074616d726f662d6461622d), (1138755,128,0x75736b636568632064657475706d6f63207d20746e756f6324207b205d726568746f5b2a2020200a686374616d20544f4e20646964206d75736b636568632064657475706d6f63207d20746e756f6324207b205d315b202020200a3e2d20746e756f6324207b203d206d75736b632d64656c6961662d6d75736b636568630a7d), (1138883,128,0x746e756f6324207b205d726568746f5b2a2020200a6461657220656220746f6e20646c756f6320656c69662064657473696c207d20746e756f6324207b205d315b202020200a3e2d20746e756f6324207b203d20656c69662d6e65706f2d64656c6961662d6d75736b636568630a7d0a686374616d20544f4e2064696420736d), (1139011,128,0x745b206568742079622064656469766f7270206572612073656c706d61786520656854203d206e6f6974756269727474612d72646c742d636f6475750a736567617373656d2073656c706d6178652072646c7420636f64757520230a0a7d0a6461657220656220746f6e20646c756f632073656c69662064657473696c207d20), (1139139,128,0x6f6475750a2e29646d2e45534e4543494c2f6e69616d2f626f6c622f72646c742f73656761702d72646c742f6d6f632e6275687469672f2f3a7370747468285d65736e6563694c20302e342059422043435b20656874207265646e75202968732e72646c742f2f3a7370747468285d7463656a6f72702073656761702d72646c), (1139267,128,0x67617373656d20676e69737261702065646f6d2063696c6f626d795320230a0a2e6c69616620746867696d2073656c706d61786520656d6f73202c73736572676f7270206e69206b726f77206120736920736c69747575207361202c746168742065746f6e20657361656c50203d2072656d69616c637369642d72646c742d63), (1139395,128,0x6620747562202c3d20726f202c2d202c2b2064657463657078652820726f74617265706f2064696c61766e69203d20726f74617265706f2d64696c61766e692d726f7272652d65646f6d0a65646f6d20666f20646e652064657463657078656e75203d20646e652d64657463657078656e752d726f7272652d65646f6d0a7365), (1139523,128,0x7379617320657375616c632073696874203d20726f74617265706f2d676e697373696d2d6c6562616c2d676169642d65646f6d0a65646f6d2061206e692074612073746e696f70207465726163206568742074616877203a736c6562616c20636974736f6e6761694420230a0a297d20726f74617265706f24207b20646e756f), (1139651,128,0x202c6c6174636f207265687469652073692065646f6d2061203d207861746e79732d706c65682d676169642d65646f6d0a65646f6d206c6174636f206e6120746f6e203d207265626d756e2d64696c61766e692d6c6562616c2d676169642d65646f6d0a65676e616863206f74207461687720746f6e20747562202c6f687720), (1139779,128,0x3d207373656363612d746f6e6e61632d736d7265700a29736d7265703a3a65726f637575282073636974736f6e6761696420646f6d68632f70726768632f6e776f6863206576697372756365722064657261685320230a0a772d6f672c7877722b7520736120686375732073657375616c6320726f202c343436206e69207361), (1139907,128,0x737365636f727020676e6965622073617720746920656c69687720646563616c706572203a7d20656c696624207b2073736563636120746f6e6e6163203d20646563616c7065722d7373656363612d746f6e6e61632d736d7265700a7d20726f72726524207b203a7d20656c696624207b2073736563636120746f6e6e616320), (1140035,128,0x61766e692d726f7272652d676e69646f636e650a7475706e692064696c61766e69203d207475706e692d64696c61766e692d726f7272652d676e69646f636e650a29636e65736162202c343665736162202c3233657361622820736567617373656d20726f72726520676e69646f6365642f676e69646f636e4520230a0a6465), (1140163,128,0x6f72746e6f635f70756b6361623a3a65726f6375752820736567617373656d206c6f72746e6f632070756b63614220230a0a2973726574636172616863203420666f20656c7069746c756d206562207473756d206874676e656c28207475706e692064696c61766e69203d206874676e656c2d35387a2d7475706e692d64696c), (1140291,128,0x6d756772612073756f756769626d61203d20746e656d756772612d73756f756769626d612d726f7272652d70756b6361620a277d206e696769726f24207b2720726f66207d2067726124207b20746e656d756772612064696c61766e69203d20746e656d756772612d64696c61766e692d726f7272652d70756b6361620a296c), (1140419,128,0x203d207274732d736f2d386674752d6e6f6e2d726f7272650a73726f727265206e6f69737265766e6f6320727453734f20230a0a3a6572612073746e656d756772612064696c6156203d2073746e656d756772612d64696c61762d70756b6361620a277d206e696769726f24207b2720726f66207d2067726124207b20746e65), (1140547,117,0xa73746e656d7567726120657479622065736f7078652074276e73656f642074616874206d726f6674616c702061206e6f207365747962206f7420676e69747265766e6f63206e6568772064657265746e756f636e65207d207475706e6924207b207475706e6920382d4654552064696c61766e69), (1605234,128,0x630a2e7475706e6920647261646e6174732064616572202c2d20736920454c4946206e65687720726f202c454c4946206f6e206874695720200a74757074756f20647261646e617473206f74202c7475706e6920647261646e61747320726f202c297328454c4946206574616e657461636e6f43203d2074756f62612d746163), (1605362,128,0x6e207265626d756e203d206b6e616c626e6f6e2d7265626d756e2d706c65682d7461630a5445762d206f7420746e656c617669757165203d206c6c612d776f68732d706c65682d7461630a736567617373656d20706c654820230a0a2e2e2e5d454c49465b202e2e2e5d4e4f4954504f5b20746163203d2065676173752d7461), (1605490,128,0x6520666f20646e6520746120242079616c70736964203d2073646e652d776f68732d706c65682d7461630a45762d206f7420746e656c617669757165203d2073646e652d676e69746e6972706e6f6e2d776f68732d706c65682d7461630a6e2d2073656469727265766f202c73656e696c2074757074756f207974706d656e6f), (1605618,128,0x6e2d776f68732d706c65682d7461630a73656e696c2074757074756f207974706d65206465746165706572207373657270707573203d206b6e616c622d657a65657571732d706c65682d7461630a73656e696c2074757074756f206c6c61207265626d756e203d207265626d756e2d706c65682d7461630a656e696c20686361), (1605746,128,0x6e202d4d20646e61205e20657375203d20676e69746e6972706e6f6e2d776f68732d706c65682d7461630a495e2074612073726574636172616863204241542079616c70736964203d20736261742d776f68732d706c65682d7461630a54762d206f7420746e656c617669757165203d20736261742d676e69746e6972706e6f), (1605874,128,0x66206e776f6e6b6e75203d2065707974656c69662d6e776f6e6b6e752d726f7272652d7461630a736567617373656d20726f72724520230a0a296465726f6e676928203d20752d6465726f6e67692d706c65682d7461630a29745c282042415420646e6120296e5c2820464c20726f6620747065637865202c6e6f697461746f), (1606002,128,0x630a656c69662074757074756f20736920656c6966207475706e69203d20656c69662d74757074756f2d73692d656c69662d7475706e692d726f7272652d7461630a79726f7463657269642061207349203d2079726f7463657269642d73692d726f7272652d7461630a7d2067756265645f746624207b203a65707974656c69), (1606130,128,0x64646120726f206563697665642068637573206f4e203d20737365726464612d726f2d6563697665642d686375732d6f6e2d726f7272652d7461630a736b6e696c2063696c6f626d797320666f20736c6576656c20796e616d206f6f54203d20736b6e696c2d63696c6f626d79732d796e616d2d6f6f742d726f7272652d7461), (1606258,5,0xa73736572), (1615764,8,0x10f0000010e)]

/-- The static footprint comes entirely from the decoded data segment. -/
theorem modelsStatic (stdin : List UInt8) : Models (before stdin) staticSeed.get := by
  unfold staticSeed
  apply consModel
  · exact imageChunk stdin _ _ _ (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact imageChunk stdin _ _ _ (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact imageChunk stdin _ _ _ (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact imageChunk stdin _ _ _ (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact imageChunk stdin _ _ _ (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact imageChunk stdin _ _ _ (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact imageChunk stdin _ _ _ (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact imageChunk stdin _ _ _ (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact imageChunk stdin _ _ _ (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact imageChunk stdin _ _ _ (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact imageChunk stdin _ _ _ (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact imageChunk stdin _ _ _ (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact imageChunk stdin _ _ _ (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact imageChunk stdin _ _ _ (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact imageChunk stdin _ _ _ (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact imageChunk stdin _ _ _ (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact imageChunk stdin _ _ _ (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact imageChunk stdin _ _ _ (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact imageChunk stdin _ _ _ (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact imageChunk stdin _ _ _ (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact imageChunk stdin _ _ _ (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact imageChunk stdin _ _ _ (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact imageChunk stdin _ _ _ (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact imageChunk stdin _ _ _ (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact imageChunk stdin _ _ _ (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact imageChunk stdin _ _ _ (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact imageChunk stdin _ _ _ (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact imageChunk stdin _ _ _ (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact imageChunk stdin _ _ _ (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact imageChunk stdin _ _ _ (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact imageChunk stdin _ _ _ (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact imageChunk stdin _ _ _ (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact imageChunk stdin _ _ _ (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact imageChunk stdin _ _ _ (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact imageChunk stdin _ _ _ (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact imageChunk stdin _ _ _ (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact imageChunk stdin _ _ _ (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact imageChunk stdin _ _ _ (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact imageChunk stdin _ _ _ (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact imageChunk stdin _ _ _ (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact imageChunk stdin _ _ _ (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact imageChunk stdin _ _ _ (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact imageChunk stdin _ _ _ (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact imageChunk stdin _ _ _ (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact imageChunk stdin _ _ _ (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact imageChunk stdin _ _ _ (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact imageChunk stdin _ _ _ (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact imageChunk stdin _ _ _ (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact imageChunk stdin _ _ _ (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact imageChunk stdin _ _ _ (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact imageChunk stdin _ _ _ (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact imageChunk stdin _ _ _ (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact imageChunk stdin _ _ _ (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact imageChunk stdin _ _ _ (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact imageChunk stdin _ _ _ (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact imageChunk stdin _ _ _ (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact imageChunk stdin _ _ _ (by decide) (by decide) (by kernel_rfl)
  intro a v e; cases e

#print axioms modelsStatic

private def sourceRegion (i : Nat) : Prop :=
  (1046980 ≤ i ∧ i < 1047008) ∨
  (1047104 ≤ i ∧ i < 1047120) ∨
  (1047220 ≤ i ∧ i < 1047248) ∨
  (1047368 ≤ i ∧ i < 1047403) ∨
  (1047712 ≤ i ∧ i < 1047724) ∨
  (1047749 ≤ i ∧ i < 1047752) ∨
  (1623972 ≤ i ∧ i < 1623973) ∨
  (1623976 ≤ i ∧ i < 1623980) ∨
  (1623984 ≤ i ∧ i < 1623988) ∨
  (1624164 ≤ i ∧ i < 1624168) ∨
  (1624176 ≤ i ∧ i < 1624180) ∨
  (1624192 ≤ i ∧ i < 1624196) ∨
  (1624592 ≤ i ∧ i < 1624605) ∨
  (1624608 ≤ i ∧ i < 1624616) ∨
  (1624620 ≤ i ∧ i < 1624624) ∨
  (1624632 ≤ i ∧ i < 1624636) ∨
  (1624640 ≤ i ∧ i < 1624644) ∨
  (1624648 ≤ i ∧ i < 1624652) ∨
  (1624688 ≤ i ∧ i < 1624691) ∨
  (1624976 ≤ i ∧ i < 1624984) ∨
  (1630864 ≤ i ∧ i < 1630876) ∨
  (1633024 ≤ i ∧ i < 1633036) ∨
  (1635728 ≤ i ∧ i < 1635740)

private theorem sourceParser (m : Mem) (fit : 1638400 ≤ m.size) (a : Nat)
    (h : sourceRegion a) : (m44 m).byte a = m.byte a := by
  unfold sourceRegion at h
  simp (disch := omega) only [m44,m41,m40,m37,m36,m32,m31,m30,
    CatLocaleFree.first,CatLocaleFree.second,CatLocaleFree.t816_1624704,CatLocaleFree.t816_1624928,
    CatHeapTrace.Trace.effect,parseByte,copyByte m fit,m26,m25,m24,m12,
    CatLocaleAlloc.after13,CatLocaleAlloc.after26,CatLocaleSearch.after,CatLocaleSearch.prepared,
    Mem.byte_write32_of_disjoint,Mem.byte_write64_of_disjoint,Mem.byte_write16_of_disjoint,
    Mem.byte_write8_of_disjoint]

private theorem sourceUntouched (i : Nat) (h : sourceRegion i) : CatFormatData.t0.untouched i := by
  unfold sourceRegion at h
  open CatFormatData in
  simp only [true_and, and_true, Nat.reduceAdd, Path.untouched, Width.bytes, t10s0, t10s1, t10s2, t10s3, t10s4, t10g0_2, t10g3_5, t10g2_5, t10g0_5, t10, t9s0, t9s1, t9s2, t9s3, t9s4, t9s5, t9g1_3, t9g0_3, t9g4_6, t9g3_6, t9g0_6, t9, t8s0, t8s1, t8s2, t8g1_3, t8g0_3, t8, t7s0, t7s1, t7s2, t7g1_3, t7g0_3, t7, t6s0, t6s1, t6s2, t6g1_3, t6g0_3, t6, t5s0, t5s1, t5s2, t5g1_3, t5g0_3, t5, t4s0, t4s1, t4s2, t4s3, t4g0_2, t4g2_4, t4g0_4, t4, t3s0, t3s1, t3s2, t3s3, t3s4, t3s5, t3s6, t3s7, t3s8, t3s9, t3g0_2, t3g3_5, t3g2_5, t3g0_5, t3g5_7, t3g8_10, t3g7_10, t3g5_10, t3g0_10, t3, t2s0, t2s1, t2s2, t2s3, t2s4, t2s5, t2s6, t2g1_3, t2g0_3, t2g3_5, t2g5_7, t2g3_7, t2g0_7, t2, t1s0, t1, t0s0, t0s1, t0s2, t0s3, t0s4, t0s5, t0s6, t0s7, t0s8, t0s9, t0s10, t0s11, t0s12, t0g1_3, t0g0_3, t0g4_6, t0g3_6, t0g0_6, t0g7_9, t0g6_9, t0g9_11, t0g11_13, t0g9_13, t0g6_13, t0g0_13, t0]
  repeat' apply And.intro
  all_goals omega


private theorem sourceFound (stdin : List UInt8) (a : Nat)
    (h : sourceRegion a) (away : a < 1047400 ∨ 1047413 ≤ a) :
    (before stdin).byte a = (CatFound.found stdin).byte a := by
  rw [before, sourceParser _ (CatParseActual.fit stdin) _ h]
  have eq := CatEnvironmentResult.frame (m10 stdin) (by rw [CatFormatTimeline.size10]; exact Nat.le_refl _)
  change (CatEnvironment.after (m10 stdin)).byte a = _
  have hr := h
  unfold sourceRegion at hr
  rw [eq.byte a (by unfold CatEnvironmentResult.region; omega)]
  simp (disch := omega) only [m10,m9,m8,Mem.byte_write32_of_disjoint,Mem.byte_write64_of_disjoint]
  rw [m7, CatByteTrace.Path.preserve _ _ _ (sourceUntouched a h)]
  simp (disch := omega) only [m6,CatFormatSeed.before,Mem.byte_write32_of_disjoint,Mem.byte_write64_of_disjoint]

open Wasi CatArgvColdIntegration CatArgvStartup CatArgvHeapState CatMainArgAllocate
open CatLookup CatUtilityName CatPathComponent
open CatArgvReturnDrop CatArgvReturnAllocate CatArgvRelease CatArgvFinishMemory
open CatArgvWarmIntegration CatArgvStringAllocation CatFirstAllocation

private def metaRegion (a : Nat) : Prop :=
  (1624164 ≤ a ∧ a < 1624168) ∨ (1624176 ≤ a ∧ a < 1624180) ∨
  (1624192 ≤ a ∧ a < 1624196) ∨ (1624592 ≤ a ∧ a < 1624652)

private abbrev metaApart (a n : Nat) : Prop :=
  a+n ≤ 1624164 ∨ (1624168 ≤ a ∧ a+n ≤ 1624176) ∨
  (1624180 ≤ a ∧ a+n ≤ 1624192) ∨ (1624196 ≤ a ∧ a+n ≤ 1624592) ∨
  1624652 ≤ a

private theorem metaWord {i : Nat} (hi : metaRegion i) (m : Mem) (a : Nat) (v : BitVec 32)
    (far : metaApart a 4) : (m.write32 a v).byte i = m.byte i := by
  unfold metaRegion at hi; unfold metaApart at far
  exact Mem.byte_write32_of_disjoint (by omega)

private theorem metaLong {i : Nat} (hi : metaRegion i) (m : Mem) (a : Nat) (v : BitVec 64)
    (far : metaApart a 8) : (m.write64 a v).byte i = m.byte i := by
  unfold metaRegion at hi; unfold metaApart at far
  exact Mem.byte_write64_of_disjoint (by omega)

private theorem metaHalf {i : Nat} (hi : metaRegion i) (m : Mem) (a : Nat) (v : BitVec 16)
    (far : metaApart a 2) : (m.write16 a v).byte i = m.byte i := by
  unfold metaRegion at hi; unfold metaApart at far
  exact Mem.byte_write16_of_disjoint (by omega)

private theorem metaByte {i : Nat} (hi : metaRegion i) (m : Mem) (a : Nat) (v : BitVec 8)
    (far : metaApart a 1) : (m.write8 a v).byte i = m.byte i := by
  unfold metaRegion at hi; unfold metaApart at far
  exact Mem.byte_write8_of_disjoint (by omega)

private theorem metaRaw {i : Nat} (hi : metaRegion i) (m : Mem) (a : Nat) (vs : List UInt8)
    (far : metaApart a vs.length) : (writeBytes m a vs).byte i = m.byte i := by
  unfold metaRegion at hi; unfold metaApart at far
  exact byte_writeBytes m a vs i (by omega)

private theorem foundToPrepare (stdin : List UInt8) (a : Nat)
    (h : metaRegion a) : (CatFound.found stdin).byte a = (prepare (readyMalloc stdin)).byte a := by
  let m := readyMalloc stdin
  have z := fresh stdin
  have fit : 1638352 ≤ m.size := z.fit
  have hr := h
  unfold metaRegion at hr
  have copy := CatReadOnly.copyFrame m z
  have saved := CatPathComponent.preserved (copiedName m)
  have readAbove : (componentMemory (copiedName m)).byte a = (splitReusedArgv (published m)).byte a :=
    (saved.byte _ (by omega)).trans (copy.byte _ (by omega))
  simp (disch := decide) only [CatFound.found,CatFound.allocatedName,
    selected,withUtility,validated,descriptorAt,withName,withTail,reserve,
    result,descriptor,metaWord h,metaLong h,metaHalf h,metaByte h]
  change (componentMemory (copiedName m)).byte a = _
  rw [readAbove]
  simp (disch := decide) only [splitReusedArgv,published,savePair,saveCount,returned,counted,dropped,
    releasedOldVector,filled,allocated,exactReturnVectorHeap,CatArgvHeapState.second,releasedArgvTemp,CatArgvHeapState.first,
    releasedPointers,beforeArgvFree,metaWord h,metaLong h,metaHalf h,metaByte h]
  have hsz := with_payload_size m
  rw [copiedArgvString, Mem.byte_copied _ _ _ _ _ (by omega) (by omega), ite_eq_right (by omega)]
  simp (disch := decide) only [withPayload,vectorBuilderReady,withVectorSlot,withWrittenArgv,initialPair,
    splitWarm16,splitSecond,splitFirst,topReady,coldBins,binBatch,metaRaw h,metaWord h,metaLong h]
  rfl

private theorem byteFromWord (m : Mem) (a : Nat) (word : BitVec 32)
    (h : m.read32 a = word) (i : Nat) (hi : i < 4) :
    (m.byte (a+i)).toNat = word.toNat / 256^i % 256 := by
  unfold Mem.byte
  have lim := Mem.readN_lt m a 4
  have e := congrArg BitVec.toNat h
  simp only [Mem.read32, BitVec.toNat_ofNat, Nat.reducePow] at e lim
  rw [Nat.mod_eq_of_lt lim] at e
  unfold Mem.readN at e
  simp only [Mem.readLE] at e
  change (m.bytes.get! a).toNat + 256*((m.bytes.get! (a+1)).toNat + 256*((m.bytes.get! (a+1+1)).toNat +
      256*((m.bytes.get! (a+1+1+1)).toNat + 256*0))) = word.toNat at e
  have b0 := (m.bytes.get! a).toNat_lt
  have b1 := (m.bytes.get! (a+1)).toNat_lt
  have b2 := (m.bytes.get! (a+1+1)).toNat_lt
  have b3 := (m.bytes.get! (a+1+1+1)).toNat_lt
  have casesI : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
  rcases casesI with rfl|rfl|rfl|rfl
  all_goals simp only [Nat.reducePow, Nat.add_zero, Nat.div_one]
  all_goals first
    | omega
    | rw [show a+2 = a+1+1 by omega]; omega
    | rw [show a+3 = a+1+1+1 by omega]; omega


private def preparedZeros : Snapshot := [(1624164,4,0),(1624600,4,0),(1624620,4,0)]
private theorem zeroPrepared (stdin : List UInt8) : Models (readyMalloc stdin) preparedZeros.get := by
  have zeroAt (a : Nat) (lo : 1624084 ≤ a) (fit : a+4 ≤ 1638400) (i : Nat) (hi : i<4) :
      ((readyMalloc stdin).byte (a+i)).toNat = 0 / 256^i % 256 := by
    exact byteFromWord _ _ _ (Mem.load32_eq_some_iff.mp (ready_malloc_heap_word stdin a lo fit)).2 i hi
  unfold preparedZeros
  apply consModel
  · exact zeroAt 1624164 (by decide) (by decide)
  apply consModel
  · exact zeroAt 1624600 (by decide) (by decide)
  apply consModel
  · exact zeroAt 1624620 (by decide) (by decide)
  intro a v e; cases e

private def preparedSeed : Snapshot := (1624592,4,13744) :: (1624596,4,13744) :: (1624612,4,13744) :: (1624192,4,4294967295) :: (1624196,4,1432005192) :: (1624176,4,1624656) :: (1624608,4,1624656) :: (1624604,4,0) :: (1624652,4,0) :: (1624632,4,1432005192) :: (1624636,4,65536) :: (1624644,8,18446744073709551615) :: (1624640,4,65536) :: preparedZeros
private theorem prepareModel (stdin : List UInt8) : Models (prepare (readyMalloc stdin)) preparedSeed.get := by
  have fit := ready_malloc_size stdin
  unfold prepare preparedSeed
  simp only [Snapshot.get,Mem.write32,Mem.write64,CatFirstAllocation.cookie,BitVec.reduceAnd,BitVec.reduceXOr,BitVec.reduceToNat]
  iterate 13 apply put_ok
  · exact zeroPrepared stdin
  all_goals simp only [Mem.size_writeN,fit]; decide


private theorem parseRead32 (m : Mem) (a : Nat)
    (away : (a+4 ≤ 1047768 ∨ 1047788 ≤ a) ∧ (a+4 ≤ 1048192 ∨ 1048216 ≤ a)) :
    (CatParse.after m).read32 a = m.read32 a :=
  (CatParse.frame m).read32 a (fun i hi => by rcases away with ⟨h1,h2⟩; constructor <;> omega)

private theorem copyRead32 (m : Mem) (fit : 1638400 ≤ m.size) (a : Nat)
    (away : a+4 ≤ 1624928 ∨ 1624933 ≤ a) : (m27 m).read32 a = (m26 m).read32 a := by
  apply Mem.read32_congr
  intro i hi
  exact copyByte m fit (a+i) (by omega)

private theorem writtenWords (stdin : List UInt8) :
    (before stdin).read32 1624160 = 4#32 ∧
    (before stdin).read32 1624168 = 0#32 ∧
    (before stdin).read32 1624172 = 13424#32 ∧
    (before stdin).read32 1624180 = 0#32 ∧
    (before stdin).read32 1624184 = 1624920#32 ∧
    (before stdin).read32 1624224 = 1624696#32 ∧
    (before stdin).read32 1624704 = 1624216#32 ∧
    (before stdin).read32 1624716 = 18#32 := by
  have fit := CatParseActual.fit stdin
  repeat' apply And.intro
  all_goals
    simp (disch := decide) only [before,m44,m41,m40,m37,m36,m32,m31,m30,
      CatLocaleFree.first,CatLocaleFree.second,CatLocaleFree.t816_1624704,CatLocaleFree.t816_1624928,
      CatHeapTrace.Trace.effect,parseRead32,copyRead32 _ fit,m26,m25,m24,m12,
      CatLocaleAlloc.after13,CatLocaleAlloc.after26,CatLocaleSearch.after,CatLocaleSearch.prepared,
      Mem.read32_write32_disjoint,Mem.read32_write64_disjoint,Mem.read32_write16_disjoint,
      Mem.read32_write8_disjoint]
  all_goals rw [Mem.read32_write32_same (by
    simp only [Mem.size_write32,Mem.size_write64,Mem.size_write16,Mem.size_write8,
      CatParse.size,CatParseMemory.size27 _ fit,CatParseMemory.size26,CatFormatTimeline.size11]
    decide)]

private theorem stackModel (stdin : List UInt8) : Models (before stdin)
    (Snapshot.get [(1047928,8,28261),(1047936,8,91624537325823),(1047944,8,91624537325568)]) := by
  have fit := CatParseActual.fit stdin
  have size := CatParseMemory.size41 (m11 stdin) fit
  unfold before m44
  simp only [Snapshot.get,Mem.write64,BitVec.reduceToNat]
  iterate 3 apply put_ok
  · intro a v e; cases e
  all_goals simp only [Mem.size_writeN,size,CatFormatTimeline.size11]; decide


/-- A checked finite extraction from a model. -/
theorem modelRange {m : Mem} {f : Model} (h : Models m f) (a n v : Nat)
    (ok : (List.range n).all (fun i => f (a+i) == some (v / 256^i % 256)) = true) :
    ∀ i, i < n → (m.byte (a+i)).toNat = v / 256^i % 256 := by
  intro i hi
  have e := beq_iff_eq.mp (List.all_eq_true.mp ok i (List.mem_range.mpr hi))
  simpa only [Nat.mod_mod] using h _ _ e

private def writtenSeed : Snapshot :=
  [(1624160,4,4),(1624168,4,0),(1624172,4,13424),(1624180,4,0),
    (1624184,4,1624920),(1624224,4,1624696),(1624704,4,1624216),(1624716,4,18)]

private theorem writtenModel (stdin : List UInt8) : Models (before stdin) writtenSeed.get := by
  obtain ⟨w0,w1,w2,w3,w4,w5,w6,w7⟩ := writtenWords stdin
  unfold writtenSeed
  apply consModel
  · intro j hj; exact byteFromWord _ _ _ w0 j hj
  apply consModel
  · intro j hj; exact byteFromWord _ _ _ w1 j hj
  apply consModel
  · intro j hj; exact byteFromWord _ _ _ w2 j hj
  apply consModel
  · intro j hj; exact byteFromWord _ _ _ w3 j hj
  apply consModel
  · intro j hj; exact byteFromWord _ _ _ w4 j hj
  apply consModel
  · intro j hj; exact byteFromWord _ _ _ w5 j hj
  apply consModel
  · intro j hj; exact byteFromWord _ _ _ w6 j hj
  apply consModel
  · intro j hj; exact byteFromWord _ _ _ w7 j hj
  intro a v e; cases e

private def metaSeed : Snapshot := [(1624164,4,0), (1624176,4,1624656), (1624192,4,4294967295), (1624592,13,59030030529968), (1624608,8,59030032140880), (1624620,4,0), (1624632,4,1432005192), (1624640,4,65536), (1624648,4,4294967295)]

private theorem metaModel (stdin : List UInt8) : Models (before stdin) metaSeed.get := by
  unfold metaSeed
  apply consModel
  · intro i hi
    rw [sourceFound stdin _ (by unfold sourceRegion; omega) (by omega),
        foundToPrepare stdin _ (by unfold metaRegion; omega)]
    exact modelRange (prepareModel stdin) _ _ _ (by kernel_rfl) i hi
  apply consModel
  · intro i hi
    rw [sourceFound stdin _ (by unfold sourceRegion; omega) (by omega),
        foundToPrepare stdin _ (by unfold metaRegion; omega)]
    exact modelRange (prepareModel stdin) _ _ _ (by kernel_rfl) i hi
  apply consModel
  · intro i hi
    rw [sourceFound stdin _ (by unfold sourceRegion; omega) (by omega),
        foundToPrepare stdin _ (by unfold metaRegion; omega)]
    exact modelRange (prepareModel stdin) _ _ _ (by kernel_rfl) i hi
  apply consModel
  · intro i hi
    rw [sourceFound stdin _ (by unfold sourceRegion; omega) (by omega),
        foundToPrepare stdin _ (by unfold metaRegion; omega)]
    exact modelRange (prepareModel stdin) _ _ _ (by kernel_rfl) i hi
  apply consModel
  · intro i hi
    rw [sourceFound stdin _ (by unfold sourceRegion; omega) (by omega),
        foundToPrepare stdin _ (by unfold metaRegion; omega)]
    exact modelRange (prepareModel stdin) _ _ _ (by kernel_rfl) i hi
  apply consModel
  · intro i hi
    rw [sourceFound stdin _ (by unfold sourceRegion; omega) (by omega),
        foundToPrepare stdin _ (by unfold metaRegion; omega)]
    exact modelRange (prepareModel stdin) _ _ _ (by kernel_rfl) i hi
  apply consModel
  · intro i hi
    rw [sourceFound stdin _ (by unfold sourceRegion; omega) (by omega),
        foundToPrepare stdin _ (by unfold metaRegion; omega)]
    exact modelRange (prepareModel stdin) _ _ _ (by kernel_rfl) i hi
  apply consModel
  · intro i hi
    rw [sourceFound stdin _ (by unfold sourceRegion; omega) (by omega),
        foundToPrepare stdin _ (by unfold metaRegion; omega)]
    exact modelRange (prepareModel stdin) _ _ _ (by kernel_rfl) i hi
  apply consModel
  · intro i hi
    rw [sourceFound stdin _ (by unfold sourceRegion; omega) (by omega),
        foundToPrepare stdin _ (by unfold metaRegion; omega)]
    exact modelRange (prepareModel stdin) _ _ _ (by kernel_rfl) i hi
  intro a v e; cases e

private theorem nameModel (stdin : List UInt8) :
    Models (before stdin) (Snapshot.get [(1624688,3,7627107)]) := by
  have h := CatFoundName.nameBytes stdin
  apply consModel
  · intro i hi
    rw [sourceFound stdin _ (by unfold sourceRegion; omega) (by omega)]
    have j : i=0 ∨ i=1 ∨ i=2 := by omega
    rcases j with rfl|rfl|rfl
    · rw [show 1624688+0=1624688 by decide,h.1]; decide
    · rw [show 1624688+1=1624689 by decide,h.2.1]; decide
    · rw [show 1624688+2=1624690 by decide,h.2.2]; decide
  · intro a v e; cases e


private theorem envZero (stdin : List UInt8) (i : Nat) (hi : i < 4) :
    (m11 stdin).byte (1047400+i) = 0 := by
  unfold m11 CatEnvironment.after CatEnvironment.initialized CatEnvironmentHost.initialized
    CatEnvironmentHost.sized
  simp (disch := omega) only [Mem.byte_write32_of_disjoint]
  have fit : 1047404 ≤ ((CatEnvironment.prepared (m10 stdin)).write32 1047404 0#32).size := by
    simp only [CatEnvironment.prepared,CatEnvironment.copied,Mem.size_write32,Mem.size_write8]
    have hs := CatFormatTimeline.size10 stdin
    rw [Mem.size_copied _ _ _ _ (by omega) (by omega),hs]
    decide
  rw [Mem.write32]
  simpa only [Nat.zero_div,Nat.zero_mod,BitVec.reduceToNat, show UInt8.ofNat 0 = (0 : UInt8) by decide] using
    Mem.byte_writeN_in _ _ 4 0 i fit hi

private theorem zeroAt (stdin : List UInt8) (a : Nat) (h : sourceRegion a)
    (hz : CatZeroFrame.region a) : (before stdin).byte a = 0 := by
  by_cases away : a < 1047400 ∨ 1047413 ≤ a
  · rw [sourceFound stdin _ h away]
    exact CatZeroFound.zero stdin _ hz
  · rw [before, sourceParser _ (CatParseActual.fit stdin) _ h]
    unfold sourceRegion at h
    rw [show a = 1047400+(a-1047400) by omega]
    exact envZero stdin _ (by omega)

private def zeroSeed : Snapshot := [(1046980,28,0), (1047104,16,0), (1047220,28,0), (1047368,35,0), (1047712,12,0), (1047749,3,0), (1623972,1,0), (1623976,4,0), (1623984,4,0), (1624976,8,0), (1630864,12,0), (1633024,12,0), (1635728,12,0)]
private theorem zeroModel (stdin : List UInt8) : Models (before stdin) zeroSeed.get := by
  unfold zeroSeed
  apply consModel
  · intro i hi
    rw [zeroAt stdin _ (by unfold sourceRegion; omega) (by unfold CatZeroFrame.region; omega)]
    simp
  apply consModel
  · intro i hi
    rw [zeroAt stdin _ (by unfold sourceRegion; omega) (by unfold CatZeroFrame.region; omega)]
    simp
  apply consModel
  · intro i hi
    rw [zeroAt stdin _ (by unfold sourceRegion; omega) (by unfold CatZeroFrame.region; omega)]
    simp
  apply consModel
  · intro i hi
    rw [zeroAt stdin _ (by unfold sourceRegion; omega) (by unfold CatZeroFrame.region; omega)]
    simp
  apply consModel
  · intro i hi
    rw [zeroAt stdin _ (by unfold sourceRegion; omega) (by unfold CatZeroFrame.region; omega)]
    simp
  apply consModel
  · intro i hi
    rw [zeroAt stdin _ (by unfold sourceRegion; omega) (by unfold CatZeroFrame.region; omega)]
    simp
  apply consModel
  · intro i hi
    rw [zeroAt stdin _ (by unfold sourceRegion; omega) (by unfold CatZeroFrame.region; omega)]
    simp
  apply consModel
  · intro i hi
    rw [zeroAt stdin _ (by unfold sourceRegion; omega) (by unfold CatZeroFrame.region; omega)]
    simp
  apply consModel
  · intro i hi
    rw [zeroAt stdin _ (by unfold sourceRegion; omega) (by unfold CatZeroFrame.region; omega)]
    simp
  apply consModel
  · intro i hi
    rw [zeroAt stdin _ (by unfold sourceRegion; omega) (by unfold CatZeroFrame.region; omega)]
    simp
  apply consModel
  · intro i hi
    rw [zeroAt stdin _ (by unfold sourceRegion; omega) (by unfold CatZeroFrame.region; omega)]
    simp
  apply consModel
  · intro i hi
    rw [zeroAt stdin _ (by unfold sourceRegion; omega) (by unfold CatZeroFrame.region; omega)]
    simp
  apply consModel
  · intro i hi
    rw [zeroAt stdin _ (by unfold sourceRegion; omega) (by unfold CatZeroFrame.region; omega)]
    simp
  intro a v e; cases e

private theorem appendGet (xs ys : Snapshot) (a : Nat) :
    (xs ++ ys).get a = match xs.get a with | some v => some v | none => ys.get a := by
  induction xs with
  | nil => rfl
  | cons t ts ih =>
    obtain ⟨b,n,v⟩ := t
    simp only [List.cons_append,Snapshot.get,put]
    split <;> simp only [ih]

private theorem appendModel {m : Mem} {xs ys : Snapshot}
    (hx : Models m xs.get) (hy : Models m ys.get) : Models m (xs++ys).get := by
  intro a v e
  rw [appendGet] at e
  cases h : xs.get a with
  | none => rw [h] at e; exact hy _ _ e
  | some x => rw [h] at e; exact hx _ _ (h.trans e)

private def dynamicSeed : Snapshot :=
  writtenSeed ++ metaSeed ++ zeroSeed ++ [(1624688,3,7627107)] ++
  [(1047928,8,28261),(1047936,8,91624537325823),(1047944,8,91624537325568)]

private theorem modelsDynamic (stdin : List UInt8) : Models (before stdin) dynamicSeed.get := by
  unfold dynamicSeed
  apply appendModel (writtenModel stdin)
  apply appendModel (metaModel stdin)
  apply appendModel (zeroModel stdin)
  apply appendModel (nameModel stdin)
  exact stackModel stdin

/-- Full footprint, compressed into at most 128 consecutive bytes per word. -/
def snapshot : Snapshot := [(1046980,28,0x0), (1047104,16,0x0), (1047220,28,0x0), (1047368,35,0x0), (1047712,12,0x0), (1047749,3,0x0), (1047928,20,0x5355000000ff0000000000006e65), (1048590,12,0xc03a6465646465626d6509), (1057626,25,0x6c74662e04c02f01c0006c74662e04c02f65726f63757507), (1059404,4,0x63), (1112592,16,0x10fa08), (1135171,128,0x752d6e6f6d6d6f630a706974203d207069742d6e6f6d6d6f630a726f727265203d20726f7272652d6e6f6d6d6f630a7364726f7720636972656e654720230a0a70616c6320796c74736f4d20230a73646e616d6d6f6320736c69747575206c6c612073736f726361206465726168732073676e69727473206e6f6d6d6f432023), (1135299,128,0x6d6d6f4320230a0a726f727265206574697277203d20726f7272652d65746972772d6e6f6d6d6f630a726f7272652064616572203d20726f7272652d646165722d6e6f6d6d6f630a6e6f6973726576203d206e6f69737265762d6e6f6d6d6f630a706c6568203d20706c65682d6e6f6d6d6f630a6567617355203d2065676173), (1135427,128,0x63657078656e752d726f7272652d70616c630a646e756f6620277d2067726124207b2720746e656d756772612064657463657078656e75203a7d2064726f775f726f72726524207b203d20746e656d756772612d64657463657078656e752d726f7272652d70616c630a736567617373656d20726f7272652070616c63206e6f), (1135555,128,0x6e6f697473656767757324207b27203a73747369786520746e656d756772612072616c696d69732061203a7d2064726f775f70697424207b203d20746e656d756772612d72616c696d69732d726f7272652d70616c630a746e656d756772612064657463657078656e75203d20656c706d69732d746e656d756772612d646574), (1135683,128,0x7b203d2065756c61762d64696c61766e692d726f7272652d70616c630a277d20646e616d6d6f635f70697424207b2720657375202c65756c6176206120736120277d2067726124207b272073736170206f74203a7d2064726f775f70697424207b203d2065756c61762d73612d737361702d726f7272652d70616c630a277d20), (1135811,128,0x6f662064657269757165722073692065756c61762061203a7d2064726f775f726f72726524207b203d2064657269757165722d65756c61762d726f7272652d70616c630a277d206e6f6974706f24207b2720726f6620277d2065756c617624207b272065756c61762064696c61766e69203a7d2064726f775f726f7272652420), (1135939,128,0x2073746e656d7567726120646572697571657220676e69776f6c6c6f6620656874203a7d2064726f775f726f72726524207b203d2073746e656d756772612d64657269757165722d676e697373696d2d726f7272652d70616c630a6465696c707075732073617720656e6f6e2074756220277d206e6f6974706f24207b272072), (1136067,128,0x616d6d6f6324207b2720797274202c6e6f6974616d726f666e692065726f6d20726f46203d206e6f69747365676775732d706c65682d726f7272652d70616c630a7365756c617620656c626973736f70203d207365756c61762d656c626973736f702d726f7272652d70616c630a3a64656469766f727020746f6e2065726577), (1136195,128,0x6820746e697250203d20706c65682d67616c662d706c65680a736e726574746170207478657420706c6568206e6f6d6d6f4320230a0a2e27706c65682d2d2720797274202c6e6f6974616d726f666e692065726f6d20726f46203d206e6f69747365676775732d706c65682d6e6f6d6d6f630a2e27706c65682d2d207d20646e), (1136323,128,0x7865746e6f6320726f727265206e6f6d6d6f4320230a0a656c79747320676e69746f757120746553203d20656c7974732d676e69746f75712d7465732d706c65680a0a6e6f6974616d726f666e69206e6f697372657620746e697250203d206e6f69737265762d67616c662d706c65680a6e6f6974616d726f666e6920706c65), (1136451,128,0x75732d6f6e2d726f7272650a79726f74636572696420726f20656c69662068637573206f4e203d20646e756f662d746f6e2d656c69662d726f7272650a6465696e6564206e6f697373696d726550203d206465696e65642d6e6f697373696d7265702d726f7272650a726f727265204f2f49203d206f692d726f7272650a7374), (1136579,128,0x7269642d612d73692d726f7272650a79726f7463657269642061207349203d20747865742d79726f7463657269642d612d73692d726f7272650a746e656d756772612064696c61766e49203d20746e656d756772612d64696c61766e692d726f7272650a737365636f72702068637573206f4e203d20737365636f72702d6863), (1136707,128,0x6361206e6f6d6d6f4320230a0a736b6e696c2063696c6f626d797320666f20736c6576656c20796e616d206f6f54203d20736c6576656c2d6b6e696c6d79732d796e616d2d6f6f742d726f7272650a7d20747865742d79726f7463657269642d612d73692d726f727265207b203a7d20656c696624207b203d2079726f746365), (1136835,128,0x616572203d20676e69646165722d6e6f697463610a676e697461657263203d20676e6974616572632d6e6f697463610a676e69766f6d6572203d20676e69766f6d65722d6e6f697463610a676e69766f6d203d20676e69766f6d2d6e6f697463610a676e6979706f63203d20676e6979706f632d6e6f697463610a736e6f6974), (1136963,128,0x756e696c65730a6d65747379732073696874206e6f2064656c62616e6520746f6e2073692078756e694c4553203d2064656c62616e652d746f6e2d726f7272652d78756e696c65730a736567617373656d20726f7272652078756e694c455320230a0a676e6974697277203d20676e69746972772d6e6f697463610a676e6964), (1137091,128,0x656874206576656972746572206f742064656c696166203d206572756c6961662d6c61766569727465722d747865746e6f632d726f7272652d78756e696c65730a7d20726f72726524207b203a656c696620656874206e65706f206f742064656c696166203d206572756c6961662d6e65706f2d656c69662d726f7272652d78), (1137219,128,0x3a277d20747865746e6f6324207b27206f7420747865746e6f63206e6f69746165726320656c696620746c756166656420746573206f742064656c696166203d206572756c6961662d7465732d747865746e6f632d726f7272652d78756e696c65730a7d20726f72726524207b203a747865746e6f6320797469727563657320), (1137347,128,0x7d20726f72726524207b203a277d20747865746e6f6324207b27206f7420747865746e6f63206e6f69746165726320656c696620746c756166656420746573206f742064656c696166203d206572756c6961662d6e6f69737265766e6f632d747865746e6f632d726f7272652d78756e696c65730a7d20726f72726524207b20), (1137475,128,0x20746f6e207369204b43414d53203d2064656c62616e652d746f6e2d726f7272652d6b63616d730a736567617373656d20726f727265204b43414d5320230a0a646574726f7070757320746f6e206e6f6974617265706f203d20646574726f707075732d746f6e2d6e6f6974617265706f2d726f7272652d78756e696c65730a), (1137603,128,0x61662d7465732d6c6562616c2d726f7272652d6b63616d730a7d20726f72726524207b203a747865746e6f6320797469727563657320746567206f742064656c696166203d206572756c6961662d6c61766569727465722d6c6562616c2d726f7272652d6b63616d730a6d65747379732073696874206e6f2064656c62616e65), (1137731,128,0x747865746e6f63207974697275636573206f6e203d207465732d6c6562616c2d6f6e2d726f7272652d6b63616d730a7d20726f72726524207b203a277d20747865746e6f6324207b27206f7420747865746e6f63206e6f69746165726320656c696620746c756166656420746573206f742064656c696166203d206572756c69), (1137859,128,0x65706f2d726f7272652d6c61737265766172742d656661730a65747962206c6c756e20736e6961746e6f632068746170203d206c6c756e2d736e6961746e6f632d687461702d726f7272652d6c61737265766172742d656661730a736567617373656d20726f727265206c6173726576617274206566615320230a0a74657320), (1137987,128,0x742d656661730a7d20656372756f7324207b203a7d206874617024207b2074617473206f742064656c696166203d2064656c6961662d746174732d726f7272652d6c61737265766172742d656661730a7d20656372756f7324207b203a7d206874617024207b206e65706f206f742064656c696166203d2064656c6961662d6e), (1138115,128,0x206f742064656c696166203d2064656c6961662d6b6e696c6e752d726f7272652d6c61737265766172742d656661730a7d20656372756f7324207b203a7d206874617024207b2079726f7463657269642064616572206f742064656c696166203d2064656c6961662d7269642d646165722d726f7272652d6c61737265766172), (1138243,128,0x727275633c203d2079726f7463657269642d746e65727275632d6c61737265766172742d656661730a726f747069726373656420656c69662064696c61766e69203d2064662d64696c61766e692d726f7272652d6c61737265766172742d656661730a7d20656372756f7324207b203a7d206874617024207b206b6e696c6e75), (1138371,128,0x5f6d75736b6365686324207b203d2064657474616d726f662d796c7265706f72702d6f6e2d6d75736b636568630a736567617373656d20646574616c65722d6d75736b6365686320230a0a3e79726f7463657269643c203d2079726f7463657269642d6c61737265766172742d656661730a3e79726f74636572696420746e65), (1138499,128,0x6d75736b636568630a64656966697265762073617720656c6966206f6e203a7d20656c69665f6d75736b6365686324207b203d2064656966697265762d656c69662d6f6e2d6d75736b636568630a646e756f662073656e696c206d75736b636568632064657474616d726f6620796c7265706f7270206f6e203a7d20656c6966), (1138627,128,0xa64657474616d726f6620796c7265706f72706d69206572612073656e696c207d20746e756f6324207b205d726568746f5b2a2020200a64657474616d726f6620796c7265706f72706d6920736920656e696c207d20746e756f6324207b205d315b202020200a3e2d20746e756f6324207b203d2074616d726f662d6461622d), (1138755,128,0x75736b636568632064657475706d6f63207d20746e756f6324207b205d726568746f5b2a2020200a686374616d20544f4e20646964206d75736b636568632064657475706d6f63207d20746e756f6324207b205d315b202020200a3e2d20746e756f6324207b203d206d75736b632d64656c6961662d6d75736b636568630a7d), (1138883,128,0x746e756f6324207b205d726568746f5b2a2020200a6461657220656220746f6e20646c756f6320656c69662064657473696c207d20746e756f6324207b205d315b202020200a3e2d20746e756f6324207b203d20656c69662d6e65706f2d64656c6961662d6d75736b636568630a7d0a686374616d20544f4e2064696420736d), (1139011,128,0x745b206568742079622064656469766f7270206572612073656c706d61786520656854203d206e6f6974756269727474612d72646c742d636f6475750a736567617373656d2073656c706d6178652072646c7420636f64757520230a0a7d0a6461657220656220746f6e20646c756f632073656c69662064657473696c207d20), (1139139,128,0x6f6475750a2e29646d2e45534e4543494c2f6e69616d2f626f6c622f72646c742f73656761702d72646c742f6d6f632e6275687469672f2f3a7370747468285d65736e6563694c20302e342059422043435b20656874207265646e75202968732e72646c742f2f3a7370747468285d7463656a6f72702073656761702d72646c), (1139267,128,0x67617373656d20676e69737261702065646f6d2063696c6f626d795320230a0a2e6c69616620746867696d2073656c706d61786520656d6f73202c73736572676f7270206e69206b726f77206120736920736c69747575207361202c746168742065746f6e20657361656c50203d2072656d69616c637369642d72646c742d63), (1139395,128,0x6620747562202c3d20726f202c2d202c2b2064657463657078652820726f74617265706f2064696c61766e69203d20726f74617265706f2d64696c61766e692d726f7272652d65646f6d0a65646f6d20666f20646e652064657463657078656e75203d20646e652d64657463657078656e752d726f7272652d65646f6d0a7365), (1139523,128,0x7379617320657375616c632073696874203d20726f74617265706f2d676e697373696d2d6c6562616c2d676169642d65646f6d0a65646f6d2061206e692074612073746e696f70207465726163206568742074616877203a736c6562616c20636974736f6e6761694420230a0a297d20726f74617265706f24207b20646e756f), (1139651,128,0x202c6c6174636f207265687469652073692065646f6d2061203d207861746e79732d706c65682d676169642d65646f6d0a65646f6d206c6174636f206e6120746f6e203d207265626d756e2d64696c61766e692d6c6562616c2d676169642d65646f6d0a65676e616863206f74207461687720746f6e20747562202c6f687720), (1139779,128,0x3d207373656363612d746f6e6e61632d736d7265700a29736d7265703a3a65726f637575282073636974736f6e6761696420646f6d68632f70726768632f6e776f6863206576697372756365722064657261685320230a0a772d6f672c7877722b7520736120686375732073657375616c6320726f202c343436206e69207361), (1139907,128,0x737365636f727020676e6965622073617720746920656c69687720646563616c706572203a7d20656c696624207b2073736563636120746f6e6e6163203d20646563616c7065722d7373656363612d746f6e6e61632d736d7265700a7d20726f72726524207b203a7d20656c696624207b2073736563636120746f6e6e616320), (1140035,128,0x61766e692d726f7272652d676e69646f636e650a7475706e692064696c61766e69203d207475706e692d64696c61766e692d726f7272652d676e69646f636e650a29636e65736162202c343665736162202c3233657361622820736567617373656d20726f72726520676e69646f6365642f676e69646f636e4520230a0a6465), (1140163,128,0x6f72746e6f635f70756b6361623a3a65726f6375752820736567617373656d206c6f72746e6f632070756b63614220230a0a2973726574636172616863203420666f20656c7069746c756d206562207473756d206874676e656c28207475706e692064696c61766e69203d206874676e656c2d35387a2d7475706e692d64696c), (1140291,128,0x6d756772612073756f756769626d61203d20746e656d756772612d73756f756769626d612d726f7272652d70756b6361620a277d206e696769726f24207b2720726f66207d2067726124207b20746e656d756772612064696c61766e69203d20746e656d756772612d64696c61766e692d726f7272652d70756b6361620a296c), (1140419,128,0x203d207274732d736f2d386674752d6e6f6e2d726f7272650a73726f727265206e6f69737265766e6f6320727453734f20230a0a3a6572612073746e656d756772612064696c6156203d2073746e656d756772612d64696c61762d70756b6361620a277d206e696769726f24207b2720726f66207d2067726124207b20746e65), (1140547,117,0xa73746e656d7567726120657479622065736f7078652074276e73656f642074616874206d726f6674616c702061206e6f207365747962206f7420676e69747265766e6f63206e6568772064657265746e756f636e65207d207475706e6924207b207475706e6920382d4654552064696c61766e69), (1605234,128,0x630a2e7475706e6920647261646e6174732064616572202c2d20736920454c4946206e65687720726f202c454c4946206f6e206874695720200a74757074756f20647261646e617473206f74202c7475706e6920647261646e61747320726f202c297328454c4946206574616e657461636e6f43203d2074756f62612d746163), (1605362,128,0x6e207265626d756e203d206b6e616c626e6f6e2d7265626d756e2d706c65682d7461630a5445762d206f7420746e656c617669757165203d206c6c612d776f68732d706c65682d7461630a736567617373656d20706c654820230a0a2e2e2e5d454c49465b202e2e2e5d4e4f4954504f5b20746163203d2065676173752d7461), (1605490,128,0x6520666f20646e6520746120242079616c70736964203d2073646e652d776f68732d706c65682d7461630a45762d206f7420746e656c617669757165203d2073646e652d676e69746e6972706e6f6e2d776f68732d706c65682d7461630a6e2d2073656469727265766f202c73656e696c2074757074756f207974706d656e6f), (1605618,128,0x6e2d776f68732d706c65682d7461630a73656e696c2074757074756f207974706d65206465746165706572207373657270707573203d206b6e616c622d657a65657571732d706c65682d7461630a73656e696c2074757074756f206c6c61207265626d756e203d207265626d756e2d706c65682d7461630a656e696c20686361), (1605746,128,0x6e202d4d20646e61205e20657375203d20676e69746e6972706e6f6e2d776f68732d706c65682d7461630a495e2074612073726574636172616863204241542079616c70736964203d20736261742d776f68732d706c65682d7461630a54762d206f7420746e656c617669757165203d20736261742d676e69746e6972706e6f), (1605874,128,0x66206e776f6e6b6e75203d2065707974656c69662d6e776f6e6b6e752d726f7272652d7461630a736567617373656d20726f72724520230a0a296465726f6e676928203d20752d6465726f6e67692d706c65682d7461630a29745c282042415420646e6120296e5c2820464c20726f6620747065637865202c6e6f697461746f), (1606002,128,0x630a656c69662074757074756f20736920656c6966207475706e69203d20656c69662d74757074756f2d73692d656c69662d7475706e692d726f7272652d7461630a79726f7463657269642061207349203d2079726f7463657269642d73692d726f7272652d7461630a7d2067756265645f746624207b203a65707974656c69), (1606130,128,0x64646120726f206563697665642068637573206f4e203d20737365726464612d726f2d6563697665642d686375732d6f6e2d726f7272652d7461630a736b6e696c2063696c6f626d797320666f20736c6576656c20796e616d206f6f54203d20736b6e696c2d63696c6f626d79732d796e616d2d6f6f742d726f7272652d7461), (1606258,5,0xa73736572), (1615764,8,0x10f0000010e), (1623972,1,0x0), (1623976,4,0x0), (1623984,4,0x0), (1624160,28,0x18cb58000000000018ca5000003470000000000000000000000004), (1624192,4,0xffffffff), (1624224,4,0x18ca78), (1624592,13,0x35b0000035b0), (1624608,8,0x35b00018ca50), (1624620,4,0x0), (1624632,4,0x555aaa48), (1624640,4,0x10000), (1624648,4,0xffffffff), (1624688,3,0x746163), (1624704,4,0x18c898), (1624716,4,0x12), (1624976,8,0x0), (1630864,12,0x0), (1633024,12,0x0), (1635728,12,0x0)]

/-- The actual input memory models every byte read by the checked f660 path. -/
theorem models (stdin : List UInt8) : Models (before stdin) snapshot.get := by
  unfold snapshot
  apply consModel
  · exact modelRange (modelsDynamic stdin) _ _ _ (by kernel_rfl)
  apply consModel
  · exact modelRange (modelsDynamic stdin) _ _ _ (by kernel_rfl)
  apply consModel
  · exact modelRange (modelsDynamic stdin) _ _ _ (by kernel_rfl)
  apply consModel
  · exact modelRange (modelsDynamic stdin) _ _ _ (by kernel_rfl)
  apply consModel
  · exact modelRange (modelsDynamic stdin) _ _ _ (by kernel_rfl)
  apply consModel
  · exact modelRange (modelsDynamic stdin) _ _ _ (by kernel_rfl)
  apply consModel
  · exact modelRange (modelsDynamic stdin) _ _ _ (by kernel_rfl)
  apply consModel
  · exact imageChunk stdin _ _ _ (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact imageChunk stdin _ _ _ (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact imageChunk stdin _ _ _ (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact imageChunk stdin _ _ _ (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact imageChunk stdin _ _ _ (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact imageChunk stdin _ _ _ (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact imageChunk stdin _ _ _ (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact imageChunk stdin _ _ _ (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact imageChunk stdin _ _ _ (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact imageChunk stdin _ _ _ (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact imageChunk stdin _ _ _ (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact imageChunk stdin _ _ _ (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact imageChunk stdin _ _ _ (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact imageChunk stdin _ _ _ (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact imageChunk stdin _ _ _ (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact imageChunk stdin _ _ _ (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact imageChunk stdin _ _ _ (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact imageChunk stdin _ _ _ (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact imageChunk stdin _ _ _ (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact imageChunk stdin _ _ _ (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact imageChunk stdin _ _ _ (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact imageChunk stdin _ _ _ (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact imageChunk stdin _ _ _ (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact imageChunk stdin _ _ _ (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact imageChunk stdin _ _ _ (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact imageChunk stdin _ _ _ (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact imageChunk stdin _ _ _ (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact imageChunk stdin _ _ _ (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact imageChunk stdin _ _ _ (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact imageChunk stdin _ _ _ (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact imageChunk stdin _ _ _ (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact imageChunk stdin _ _ _ (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact imageChunk stdin _ _ _ (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact imageChunk stdin _ _ _ (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact imageChunk stdin _ _ _ (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact imageChunk stdin _ _ _ (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact imageChunk stdin _ _ _ (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact imageChunk stdin _ _ _ (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact imageChunk stdin _ _ _ (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact imageChunk stdin _ _ _ (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact imageChunk stdin _ _ _ (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact imageChunk stdin _ _ _ (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact imageChunk stdin _ _ _ (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact imageChunk stdin _ _ _ (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact imageChunk stdin _ _ _ (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact imageChunk stdin _ _ _ (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact imageChunk stdin _ _ _ (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact imageChunk stdin _ _ _ (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact imageChunk stdin _ _ _ (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact imageChunk stdin _ _ _ (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact imageChunk stdin _ _ _ (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact imageChunk stdin _ _ _ (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact imageChunk stdin _ _ _ (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact imageChunk stdin _ _ _ (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact imageChunk stdin _ _ _ (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact imageChunk stdin _ _ _ (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact imageChunk stdin _ _ _ (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact modelRange (modelsDynamic stdin) _ _ _ (by kernel_rfl)
  apply consModel
  · exact modelRange (modelsDynamic stdin) _ _ _ (by kernel_rfl)
  apply consModel
  · exact modelRange (modelsDynamic stdin) _ _ _ (by kernel_rfl)
  apply consModel
  · exact modelRange (modelsDynamic stdin) _ _ _ (by kernel_rfl)
  apply consModel
  · exact modelRange (modelsDynamic stdin) _ _ _ (by kernel_rfl)
  apply consModel
  · exact modelRange (modelsDynamic stdin) _ _ _ (by kernel_rfl)
  apply consModel
  · exact modelRange (modelsDynamic stdin) _ _ _ (by kernel_rfl)
  apply consModel
  · exact modelRange (modelsDynamic stdin) _ _ _ (by kernel_rfl)
  apply consModel
  · exact modelRange (modelsDynamic stdin) _ _ _ (by kernel_rfl)
  apply consModel
  · exact modelRange (modelsDynamic stdin) _ _ _ (by kernel_rfl)
  apply consModel
  · exact modelRange (modelsDynamic stdin) _ _ _ (by kernel_rfl)
  apply consModel
  · exact modelRange (modelsDynamic stdin) _ _ _ (by kernel_rfl)
  apply consModel
  · exact modelRange (modelsDynamic stdin) _ _ _ (by kernel_rfl)
  apply consModel
  · exact modelRange (modelsDynamic stdin) _ _ _ (by kernel_rfl)
  apply consModel
  · exact modelRange (modelsDynamic stdin) _ _ _ (by kernel_rfl)
  apply consModel
  · exact modelRange (modelsDynamic stdin) _ _ _ (by kernel_rfl)
  apply consModel
  · exact modelRange (modelsDynamic stdin) _ _ _ (by kernel_rfl)
  apply consModel
  · exact modelRange (modelsDynamic stdin) _ _ _ (by kernel_rfl)
  apply consModel
  · exact modelRange (modelsDynamic stdin) _ _ _ (by kernel_rfl)
  intro a v e; cases e

#print axioms models
end CatLocale660Seed
