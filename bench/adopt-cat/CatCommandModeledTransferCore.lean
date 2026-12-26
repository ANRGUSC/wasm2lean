/- Track the finite f18 entry footprint through the exact locale tail,
   locale deallocation, dispatch allocator, and argument stores. The
   input is a projection of the f660 output model plus preserved bytes. -/
import CatCommandSeedParts
import CatLocaleTailCompose
import CatCommand
open Wasm2Lean CatByteTrace
namespace CatCommandModeledTransferCore
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option Elab.async false
attribute [local irreducible] Mem.write8 Mem.write16 Mem.write32 Mem.write64 Mem.writeN Mem.copied Coreutils.module
abbrev P := CatStartupCopy.Path
abbrev S := Snapshot
def known : S := [(1047928,9,0xff0000000000006e65), (1047940,8,0x5355), (1048192,32,0x6e650000000200194c6000000004000000010018cb6000000001), (1048224,32,0xffd780000000000005355000000ff), (1048256,32,0x59000000170000007f00195d6000000000), (1059404,4,0x63), (1624160,28,0x197428001950680018ca5000008ba0000000100000000000000014), (1624192,4,0xfffffff8), (1624224,4,0x18ca78), (1624240,4,0x194c78), (1624688,3,0x746163), (1624704,4,0x18c898), (1624716,4,0x12), (1624924,4,0x23), (1624976,8,0x1100196d10), (1625175,5,0x6567617355), (1630560,8,0x4800191dc0), (1631328,12,0x50018cc57fffffffe), (1633024,12,0x65676173752d6e6f6d6d6f63), (1640192,4,0x18e150), (1646112,4,0x0), (1646128,12,0x10018e46000000004), (1657952,8,0x19682000190700), (1657984,4,0x18c8a8), (1658012,4,0x32), (1658064,12,0x2400195fbcfffffffe), (1658288,30,0x73646e652d676e69746e6972706e6f6e2d776f68732d706c65682d746163), (1658336,15,0x7265626d756e2d706c65682d746163), (1658368,12,0x3b00195dfcfffffffe), (1658420,12,0x3500195e39fffffffe), (1658592,12,0x1900195e7bfffffffe), (1658816,22,0x6b6e616c622d657a65657571732d706c65682d746163), (1658848,30,0x736261742d676e69746e6972706e6f6e2d776f68732d706c65682d746163), (1658896,18,0x736261742d776f68732d706c65682d746163), (1658928,25,0x676e69746e6972706e6f6e2d776f68732d706c65682d746163), (1658960,18,0x752d6465726f6e67692d706c65682d746163), (1659004,4,0x32), (1659452,20,0xb00000001000000000000001200195050), (1659572,20,0x1000000000000000900196830), (1660244,20,0xa00000001000000000000001900195030), (1660656,4,0x24), (1660676,20,0x500000001000000000000001200196890), (1660820,20,0x300000001000000000000001800196870), (1661012,20,0x400000001000000000000001e00194db0), (1661036,20,0x700000001000000000000001600194fc0), (1661132,20,0x200000000000000000000000c0018eb00), (1661276,20,0x800000001000000000000001e00194fe0), (1661396,20,0x600000001000000000000000f00194de0), (1661684,20,0x900000001000000000000001200195010), (1661708,20,0x200000001000000000000001100196850), (1661804,20,0x100000001000000000000000900196840), (1662324,12,0x3a781e7235292b68252cff64), (1662341,32,0x30240a2d353631574f68256c1d77ff032b755f3e120e2c21785c61100eff7536), (1662373,8,0x6f0317014d547e0b), (1662389,8,0x7201482355ff0930), (1662414,16,0xff20ff791fffff5125ffffff33013670), (1662460,32,0x647261646e61747320726f202c297328454c4946206574616e657461636e6f43), (1662492,27,0xa74757074756f20647261646e617473206f74202c7475706e6920), (1662521,32,0x2c2d20736920454c4946206e65687720726f202c454c4946206f6e2068746957), (1662553,21,0x2e7475706e6920647261646e617473206461657220), (1662587,25,0x2e2e2e5d454c49465b202e2e2e5d4e4f4954504f5b20746163), (1662650,18,0x5445762d206f7420746e656c617669757165), (1662696,32,0x766f202c73656e696c2074757074756f207974706d656e6f6e207265626d756e), (1662728,10,0x6e2d2073656469727265), (1662772,17,0x45762d206f7420746e656c617669757165), (1662811,29,0x656e696c206863616520666f20646e6520746120242079616c70736964), (1662859,23,0x73656e696c2074757074756f206c6c61207265626d756e), (1662908,32,0x6c2074757074756f207974706d65206465746165706572207373657270707573), (1662940,4,0x73656e69), (1662978,17,0x54762d206f7420746e656c617669757165), (1663017,28,0x495e2074612073726574636172616863204241542079616c70736964), (1663074,32,0x6f6620747065637865202c6e6f697461746f6e202d4d20646e61205e20657375), (1663106,22,0x29745c282042415420646e6120296e5c2820464c2072), (1663150,9,0x296465726f6e676928), (1663488,12,0x1200195ebafffffffe), (1663712,12,0x2a00195ee8fffffffe), (1663936,12,0x1100195f34fffffffe), (1664160,12,0x1d00195f5bfffffffe), (1664384,12,0x1700195f8bfffffffe), (1665056,4,0x18cb80), (1665072,9,0x74756f62612d746163), (1665088,9,0x65676173752d746163), (1665104,17,0x6c6c612d776f68732d706c65682d746163), (1665136,24,0x6b6e616c626e6f6e2d7265626d756e2d706c65682d746163), (1665168,18,0x73646e652d776f68732d706c65682d746163), (1665200,12,0x1100196002fffffffe), (1665424,12,0x1c00196029fffffffe), (1665648,12,0x3600196062fffffffe), (1665872,12,0x9001960aefffffffe), (1666320,4,0x0), (1666336,12,0x200194e0000000004), (1666368,4,0x0), (1666384,12,0x100194ee000000004), (1666416,4,0x0), (1666432,12,0x10019620000000004), (1666464,4,0x0), (1666480,12,0x1001962e000000004), (1666512,4,0x0), (1666528,12,0x1001963c000000004), (1666560,4,0x0), (1666576,12,0x1001964a000000004), (1666608,4,0x0), (1666624,12,0x10019658000000004), (1666656,4,0x0), (1666672,12,0x100194cd000000004), (1666704,4,0x0), (1666720,12,0x1001968b000000004), (1666752,4,0x0), (1666768,12,0x10019699000000004), (1666800,4,0x0), (1666816,12,0x100196a7000000004), (1666848,4,0x0), (1666864,12,0x100196b5000000004), (1670016,8,0x0), (1670028,4,0x0), (1670048,8,0x0), (1670272,8,0x0), (1670304,4,0x0), (1670309,3,0x0), (1670324,8,0x0), (1670336,4,0x0), (1670356,8,0x0), (1670580,8,0x0), (1670612,4,0x0), (1670617,3,0x0), (1670632,8,0x0), (1670644,4,0x0), (1670664,8,0x0), (1670888,8,0x0), (1670912,4,0x0), (1670920,4,0x0), (1670925,15,0x0)]
def seed45 : S := known ++ CatLocaleTailSeed.residual
theorem copyEffect (m : Mem) (d s n v : Nat) (hs : s+n ≤ m.size) (hd : d+n ≤ m.size)
    (h : m.copy d s n = some (m.writeN d n v)) : m.copied d s n = m.writeN d n v :=
  Option.some.inj ((Mem.copy_eq_some hs hd).symm.trans h)
def p46 : P := (.leaf (.write .b64 1048048 4296592224))
def seed46 : S := (1048048,8,4296592224)::seed45
theorem state_46 {found : Mem} (fr : CatLocale.Frames found)
    (fit : 1703936 ≤ (fr.snap 45).size)
    (h : Models (fr.snap 45) seed45.get) :
    1703936 ≤ (fr.snap 46).size ∧ Models (fr.snap 46) seed46.get := by
  have hv := CatStartupCopy.Snapshot.sound p46 (fr.snap 45) 1703936 seed45 seed46 fit h (by kernel_rfl)
  have e : fr.snap 46 = p46.effect (fr.snap 45) := rfl
  rw [e, CatStartupCopy.Path.size]
  exact ⟨fit, hv.2⟩
def p47 : P := (.leaf (.write .b64 1048056 7120849618337796))
def seed47 : S := (1048056,8,7120849618337796)::seed46
theorem state_47 {found : Mem} (fr : CatLocale.Frames found)
    (fit : 1703936 ≤ (fr.snap 46).size)
    (h : Models (fr.snap 46) seed46.get) :
    1703936 ≤ (fr.snap 47).size ∧ Models (fr.snap 47) seed47.get := by
  have hv := CatStartupCopy.Snapshot.sound p47 (fr.snap 46) 1703936 seed46 seed47 fit h (by kernel_rfl)
  have e : fr.snap 47 = p47.effect (fr.snap 46) := rfl
  rw [e, CatStartupCopy.Path.size]
  exact ⟨fit, hv.2⟩
def p48 : P := (.leaf (.write .b64 1048064 121380070752258))
def seed48 : S := (1048064,8,121380070752258)::seed47
theorem state_48 {found : Mem} (fr : CatLocale.Frames found)
    (fit : 1703936 ≤ (fr.snap 47).size)
    (h : Models (fr.snap 47) seed47.get) :
    1703936 ≤ (fr.snap 48).size ∧ Models (fr.snap 48) seed48.get := by
  have hv := CatStartupCopy.Snapshot.sound p48 (fr.snap 47) 1703936 seed47 seed48 fit h (by kernel_rfl)
  have e : fr.snap 48 = p48.effect (fr.snap 47) := rfl
  rw [e, CatStartupCopy.Path.size]
  exact ⟨fit, hv.2⟩
def p49 : P := (.leaf (.write .b64 1048072 1095216660480))
def seed49 : S := (1048072,8,1095216660480)::seed48
theorem state_49 {found : Mem} (fr : CatLocale.Frames found)
    (fit : 1703936 ≤ (fr.snap 48).size)
    (h : Models (fr.snap 48) seed48.get) :
    1703936 ≤ (fr.snap 49).size ∧ Models (fr.snap 49) seed49.get := by
  have hv := CatStartupCopy.Snapshot.sound p49 (fr.snap 48) 1703936 seed48 seed49 fit h (by kernel_rfl)
  have e : fr.snap 49 = p49.effect (fr.snap 48) := rfl
  rw [e, CatStartupCopy.Path.size]
  exact ⟨fit, hv.2⟩
def p50 : P := (.leaf (.write .b64 1048080 21333))
def seed50 : S := (1048080,8,21333)::seed49
theorem state_50 {found : Mem} (fr : CatLocale.Frames found)
    (fit : 1703936 ≤ (fr.snap 49).size)
    (h : Models (fr.snap 49) seed49.get) :
    1703936 ≤ (fr.snap 50).size ∧ Models (fr.snap 50) seed50.get := by
  have hv := CatStartupCopy.Snapshot.sound p50 (fr.snap 49) 1703936 seed49 seed50 fit h (by kernel_rfl)
  have e : fr.snap 50 = p50.effect (fr.snap 49) := rfl
  rw [e, CatStartupCopy.Path.size]
  exact ⟨fit, hv.2⟩
def p51 : P := (.leaf (.write .b64 1048088 1047928))
def seed51 : S := (1048088,8,1047928)::seed50
theorem state_51 {found : Mem} (fr : CatLocale.Frames found)
    (fit : 1703936 ≤ (fr.snap 50).size)
    (h : Models (fr.snap 50) seed50.get) :
    1703936 ≤ (fr.snap 51).size ∧ Models (fr.snap 51) seed51.get := by
  have hv := CatStartupCopy.Snapshot.sound p51 (fr.snap 50) 1703936 seed50 seed51 fit h (by kernel_rfl)
  have e : fr.snap 51 = p51.effect (fr.snap 50) := rfl
  rw [e, CatStartupCopy.Path.size]
  exact ⟨fit, hv.2⟩
def p52 : P := (.leaf (.write .b32 1048136 0))
def seed52 : S := (1048136,4,0)::seed51
theorem state_52 {found : Mem} (fr : CatLocale.Frames found)
    (fit : 1703936 ≤ (fr.snap 51).size)
    (h : Models (fr.snap 51) seed51.get) :
    1703936 ≤ (fr.snap 52).size ∧ Models (fr.snap 52) seed52.get := by
  have hv := CatStartupCopy.Snapshot.sound p52 (fr.snap 51) 1703936 seed51 seed52 fit h (by kernel_rfl)
  have e : fr.snap 52 = p52.effect (fr.snap 51) := rfl
  rw [e, CatStartupCopy.Path.size]
  exact ⟨fit, hv.2⟩
def p53 : P := (.leaf (.write .b64 1048128 0))
def seed53 : S := (1048128,8,0)::seed52
theorem state_53 {found : Mem} (fr : CatLocale.Frames found)
    (fit : 1703936 ≤ (fr.snap 52).size)
    (h : Models (fr.snap 52) seed52.get) :
    1703936 ≤ (fr.snap 53).size ∧ Models (fr.snap 53) seed53.get := by
  have hv := CatStartupCopy.Snapshot.sound p53 (fr.snap 52) 1703936 seed52 seed53 fit h (by kernel_rfl)
  have e : fr.snap 53 = p53.effect (fr.snap 52) := rfl
  rw [e, CatStartupCopy.Path.size]
  exact ⟨fit, hv.2⟩
def p54 : P := (.leaf (.write .b64 1048120 382252089367))
def seed54 : S := (1048120,8,382252089367)::seed53
theorem state_54 {found : Mem} (fr : CatLocale.Frames found)
    (fit : 1703936 ≤ (fr.snap 53).size)
    (h : Models (fr.snap 53) seed53.get) :
    1703936 ≤ (fr.snap 54).size ∧ Models (fr.snap 54) seed54.get := by
  have hv := CatStartupCopy.Snapshot.sound p54 (fr.snap 53) 1703936 seed53 seed54 fit h (by kernel_rfl)
  have e : fr.snap 54 = p54.effect (fr.snap 53) := rfl
  rw [e, CatStartupCopy.Path.size]
  exact ⟨fit, hv.2⟩
def p55 : P := (.leaf (.write .b64 1048112 545462508896))
def seed55 : S := (1048112,8,545462508896)::seed54
theorem state_55 {found : Mem} (fr : CatLocale.Frames found)
    (fit : 1703936 ≤ (fr.snap 54).size)
    (h : Models (fr.snap 54) seed54.get) :
    1703936 ≤ (fr.snap 55).size ∧ Models (fr.snap 55) seed55.get := by
  have hv := CatStartupCopy.Snapshot.sound p55 (fr.snap 54) 1703936 seed54 seed55 fit h (by kernel_rfl)
  have e : fr.snap 55 = p55.effect (fr.snap 54) := rfl
  rw [e, CatStartupCopy.Path.size]
  exact ⟨fit, hv.2⟩
def p56 : P := (.leaf (.write .b64 1048104 0))
def seed56 : S := (1048104,8,0)::seed55
theorem state_56 {found : Mem} (fr : CatLocale.Frames found)
    (fit : 1703936 ≤ (fr.snap 55).size)
    (h : Models (fr.snap 55) seed55.get) :
    1703936 ≤ (fr.snap 56).size ∧ Models (fr.snap 56) seed56.get := by
  have hv := CatStartupCopy.Snapshot.sound p56 (fr.snap 55) 1703936 seed55 seed56 fit h (by kernel_rfl)
  have e : fr.snap 56 = p56.effect (fr.snap 55) := rfl
  rw [e, CatStartupCopy.Path.size]
  exact ⟨fit, hv.2⟩
def p57 : P := (.leaf (.write .b64 1048096 0))
def seed57 : S := (1048096,8,0)::seed56
theorem state_57 {found : Mem} (fr : CatLocale.Frames found)
    (fit : 1703936 ≤ (fr.snap 56).size)
    (h : Models (fr.snap 56) seed56.get) :
    1703936 ≤ (fr.snap 57).size ∧ Models (fr.snap 57) seed57.get := by
  have hv := CatStartupCopy.Snapshot.sound p57 (fr.snap 56) 1703936 seed56 seed57 fit h (by kernel_rfl)
  have e : fr.snap 57 = p57.effect (fr.snap 56) := rfl
  rw [e, CatStartupCopy.Path.size]
  exact ⟨fit, hv.2⟩
def p58 : P := (.leaf (.write .b64 1048144 4296592224))
def seed58 : S := (1048144,8,4296592224)::seed57
theorem state_58 {found : Mem} (fr : CatLocale.Frames found)
    (fit : 1703936 ≤ (fr.snap 57).size)
    (h : Models (fr.snap 57) seed57.get) :
    1703936 ≤ (fr.snap 58).size ∧ Models (fr.snap 58) seed58.get := by
  have hv := CatStartupCopy.Snapshot.sound p58 (fr.snap 57) 1703936 seed57 seed58 fit h (by kernel_rfl)
  have e : fr.snap 58 = p58.effect (fr.snap 57) := rfl
  rw [e, CatStartupCopy.Path.size]
  exact ⟨fit, hv.2⟩
def p59 : P := (.leaf (.write .b64 1048152 7120849618337796))
def seed59 : S := (1048152,8,7120849618337796)::seed58
theorem state_59 {found : Mem} (fr : CatLocale.Frames found)
    (fit : 1703936 ≤ (fr.snap 58).size)
    (h : Models (fr.snap 58) seed58.get) :
    1703936 ≤ (fr.snap 59).size ∧ Models (fr.snap 59) seed59.get := by
  have hv := CatStartupCopy.Snapshot.sound p59 (fr.snap 58) 1703936 seed58 seed59 fit h (by kernel_rfl)
  have e : fr.snap 59 = p59.effect (fr.snap 58) := rfl
  rw [e, CatStartupCopy.Path.size]
  exact ⟨fit, hv.2⟩
def p60 : P := (.leaf (.write .b64 1048160 121380070752258))
def seed60 : S := (1048160,8,121380070752258)::seed59
theorem state_60 {found : Mem} (fr : CatLocale.Frames found)
    (fit : 1703936 ≤ (fr.snap 59).size)
    (h : Models (fr.snap 59) seed59.get) :
    1703936 ≤ (fr.snap 60).size ∧ Models (fr.snap 60) seed60.get := by
  have hv := CatStartupCopy.Snapshot.sound p60 (fr.snap 59) 1703936 seed59 seed60 fit h (by kernel_rfl)
  have e : fr.snap 60 = p60.effect (fr.snap 59) := rfl
  rw [e, CatStartupCopy.Path.size]
  exact ⟨fit, hv.2⟩
def p61 : P := (.leaf (.write .b64 1048168 1095216660480))
def seed61 : S := (1048168,8,1095216660480)::seed60
theorem state_61 {found : Mem} (fr : CatLocale.Frames found)
    (fit : 1703936 ≤ (fr.snap 60).size)
    (h : Models (fr.snap 60) seed60.get) :
    1703936 ≤ (fr.snap 61).size ∧ Models (fr.snap 61) seed61.get := by
  have hv := CatStartupCopy.Snapshot.sound p61 (fr.snap 60) 1703936 seed60 seed61 fit h (by kernel_rfl)
  have e : fr.snap 61 = p61.effect (fr.snap 60) := rfl
  rw [e, CatStartupCopy.Path.size]
  exact ⟨fit, hv.2⟩
def p62 : P := (.leaf (.write .b64 1048176 21333))
def seed62 : S := (1048176,8,21333)::seed61
theorem state_62 {found : Mem} (fr : CatLocale.Frames found)
    (fit : 1703936 ≤ (fr.snap 61).size)
    (h : Models (fr.snap 61) seed61.get) :
    1703936 ≤ (fr.snap 62).size ∧ Models (fr.snap 62) seed62.get := by
  have hv := CatStartupCopy.Snapshot.sound p62 (fr.snap 61) 1703936 seed61 seed62 fit h (by kernel_rfl)
  have e : fr.snap 62 = p62.effect (fr.snap 61) := rfl
  rw [e, CatStartupCopy.Path.size]
  exact ⟨fit, hv.2⟩
def p63 : P := (.leaf (.write .b64 1048184 1047928))
def seed63 : S := (1048184,8,1047928)::seed62
theorem state_63 {found : Mem} (fr : CatLocale.Frames found)
    (fit : 1703936 ≤ (fr.snap 62).size)
    (h : Models (fr.snap 62) seed62.get) :
    1703936 ≤ (fr.snap 63).size ∧ Models (fr.snap 63) seed63.get := by
  have hv := CatStartupCopy.Snapshot.sound p63 (fr.snap 62) 1703936 seed62 seed63 fit h (by kernel_rfl)
  have e : fr.snap 63 = p63.effect (fr.snap 62) := rfl
  rw [e, CatStartupCopy.Path.size]
  exact ⟨fit, hv.2⟩
def p64 : P := .skip
def seed64 : S := seed63
theorem state_64 {found : Mem} (fr : CatLocale.Frames found)
    (fit : 1703936 ≤ (fr.snap 63).size)
    (h : Models (fr.snap 63) seed63.get) :
    1703936 ≤ (fr.snap 64).size ∧ Models (fr.snap 64) seed64.get := by
  have hv := CatStartupCopy.Snapshot.sound p64 (fr.snap 63) 1703936 seed63 seed64 fit h (by kernel_rfl)
  have e : fr.snap 64 = p64.effect (fr.snap 63) := rfl
  rw [e, CatStartupCopy.Path.size]
  exact ⟨fit, hv.2⟩
def p65 : P := (.leaf (.write .b64 1048040 1047928))
def seed65 : S := (1048040,8,1047928)::seed64
theorem state_65 {found : Mem} (fr : CatLocale.Frames found)
    (fit : 1703936 ≤ (fr.snap 64).size)
    (h : Models (fr.snap 64) seed64.get) :
    1703936 ≤ (fr.snap 65).size ∧ Models (fr.snap 65) seed65.get := by
  have hv := CatStartupCopy.Snapshot.sound p65 (fr.snap 64) 1703936 seed64 seed65 fit h (by kernel_rfl)
  have e : fr.snap 65 = p65.effect (fr.snap 64) := rfl
  rw [e, CatStartupCopy.Path.size]
  exact ⟨fit, hv.2⟩
def p66 : P := (.leaf (.write .b64 1048032 21333))
def seed66 : S := (1048032,8,21333)::seed65
theorem state_66 {found : Mem} (fr : CatLocale.Frames found)
    (fit : 1703936 ≤ (fr.snap 65).size)
    (h : Models (fr.snap 65) seed65.get) :
    1703936 ≤ (fr.snap 66).size ∧ Models (fr.snap 66) seed66.get := by
  have hv := CatStartupCopy.Snapshot.sound p66 (fr.snap 65) 1703936 seed65 seed66 fit h (by kernel_rfl)
  have e : fr.snap 66 = p66.effect (fr.snap 65) := rfl
  rw [e, CatStartupCopy.Path.size]
  exact ⟨fit, hv.2⟩
def p67 : P := (.leaf (.write .b64 1048024 1095216660480))
def seed67 : S := (1048024,8,1095216660480)::seed66
theorem state_67 {found : Mem} (fr : CatLocale.Frames found)
    (fit : 1703936 ≤ (fr.snap 66).size)
    (h : Models (fr.snap 66) seed66.get) :
    1703936 ≤ (fr.snap 67).size ∧ Models (fr.snap 67) seed67.get := by
  have hv := CatStartupCopy.Snapshot.sound p67 (fr.snap 66) 1703936 seed66 seed67 fit h (by kernel_rfl)
  have e : fr.snap 67 = p67.effect (fr.snap 66) := rfl
  rw [e, CatStartupCopy.Path.size]
  exact ⟨fit, hv.2⟩
def p68 : P := (.leaf (.write .b64 1048016 121380070752258))
def seed68 : S := (1048016,8,121380070752258)::seed67
theorem state_68 {found : Mem} (fr : CatLocale.Frames found)
    (fit : 1703936 ≤ (fr.snap 67).size)
    (h : Models (fr.snap 67) seed67.get) :
    1703936 ≤ (fr.snap 68).size ∧ Models (fr.snap 68) seed68.get := by
  have hv := CatStartupCopy.Snapshot.sound p68 (fr.snap 67) 1703936 seed67 seed68 fit h (by kernel_rfl)
  have e : fr.snap 68 = p68.effect (fr.snap 67) := rfl
  rw [e, CatStartupCopy.Path.size]
  exact ⟨fit, hv.2⟩
def p69 : P := (.leaf (.write .b64 1048008 7120849618337796))
def seed69 : S := (1048008,8,7120849618337796)::seed68
theorem state_69 {found : Mem} (fr : CatLocale.Frames found)
    (fit : 1703936 ≤ (fr.snap 68).size)
    (h : Models (fr.snap 68) seed68.get) :
    1703936 ≤ (fr.snap 69).size ∧ Models (fr.snap 69) seed69.get := by
  have hv := CatStartupCopy.Snapshot.sound p69 (fr.snap 68) 1703936 seed68 seed69 fit h (by kernel_rfl)
  have e : fr.snap 69 = p69.effect (fr.snap 68) := rfl
  rw [e, CatStartupCopy.Path.size]
  exact ⟨fit, hv.2⟩
def p70 : P := (.leaf (.write .b64 1048000 4296592224))
def seed70 : S := (1048000,8,4296592224)::seed69
theorem state_70 {found : Mem} (fr : CatLocale.Frames found)
    (fit : 1703936 ≤ (fr.snap 69).size)
    (h : Models (fr.snap 69) seed69.get) :
    1703936 ≤ (fr.snap 70).size ∧ Models (fr.snap 70) seed70.get := by
  have hv := CatStartupCopy.Snapshot.sound p70 (fr.snap 69) 1703936 seed69 seed70 fit h (by kernel_rfl)
  have e : fr.snap 70 = p70.effect (fr.snap 69) := rfl
  rw [e, CatStartupCopy.Path.size]
  exact ⟨fit, hv.2⟩
def p71 : P := (.leaf (.write .b64 1047952 0))
def seed71 : S := (1047952,8,0)::seed70
theorem state_71 {found : Mem} (fr : CatLocale.Frames found)
    (fit : 1703936 ≤ (fr.snap 70).size)
    (h : Models (fr.snap 70) seed70.get) :
    1703936 ≤ (fr.snap 71).size ∧ Models (fr.snap 71) seed71.get := by
  have hv := CatStartupCopy.Snapshot.sound p71 (fr.snap 70) 1703936 seed70 seed71 fit h (by kernel_rfl)
  have e : fr.snap 71 = p71.effect (fr.snap 70) := rfl
  rw [e, CatStartupCopy.Path.size]
  exact ⟨fit, hv.2⟩
def p72 : P := (.leaf (.write .b64 1047960 0))
def seed72 : S := (1047960,8,0)::seed71
theorem state_72 {found : Mem} (fr : CatLocale.Frames found)
    (fit : 1703936 ≤ (fr.snap 71).size)
    (h : Models (fr.snap 71) seed71.get) :
    1703936 ≤ (fr.snap 72).size ∧ Models (fr.snap 72) seed72.get := by
  have hv := CatStartupCopy.Snapshot.sound p72 (fr.snap 71) 1703936 seed71 seed72 fit h (by kernel_rfl)
  have e : fr.snap 72 = p72.effect (fr.snap 71) := rfl
  rw [e, CatStartupCopy.Path.size]
  exact ⟨fit, hv.2⟩
def p73 : P := (.leaf (.write .b64 1047968 545462508896))
def seed73 : S := (1047968,8,545462508896)::seed72
theorem state_73 {found : Mem} (fr : CatLocale.Frames found)
    (fit : 1703936 ≤ (fr.snap 72).size)
    (h : Models (fr.snap 72) seed72.get) :
    1703936 ≤ (fr.snap 73).size ∧ Models (fr.snap 73) seed73.get := by
  have hv := CatStartupCopy.Snapshot.sound p73 (fr.snap 72) 1703936 seed72 seed73 fit h (by kernel_rfl)
  have e : fr.snap 73 = p73.effect (fr.snap 72) := rfl
  rw [e, CatStartupCopy.Path.size]
  exact ⟨fit, hv.2⟩
def p74 : P := (.leaf (.write .b64 1047976 382252089367))
def seed74 : S := (1047976,8,382252089367)::seed73
theorem state_74 {found : Mem} (fr : CatLocale.Frames found)
    (fit : 1703936 ≤ (fr.snap 73).size)
    (h : Models (fr.snap 73) seed73.get) :
    1703936 ≤ (fr.snap 74).size ∧ Models (fr.snap 74) seed74.get := by
  have hv := CatStartupCopy.Snapshot.sound p74 (fr.snap 73) 1703936 seed73 seed74 fit h (by kernel_rfl)
  have e : fr.snap 74 = p74.effect (fr.snap 73) := rfl
  rw [e, CatStartupCopy.Path.size]
  exact ⟨fit, hv.2⟩
def p75 : P := (.leaf (.write .b64 1047984 0))
def seed75 : S := (1047984,8,0)::seed74
theorem state_75 {found : Mem} (fr : CatLocale.Frames found)
    (fit : 1703936 ≤ (fr.snap 74).size)
    (h : Models (fr.snap 74) seed74.get) :
    1703936 ≤ (fr.snap 75).size ∧ Models (fr.snap 75) seed75.get := by
  have hv := CatStartupCopy.Snapshot.sound p75 (fr.snap 74) 1703936 seed74 seed75 fit h (by kernel_rfl)
  have e : fr.snap 75 = p75.effect (fr.snap 74) := rfl
  rw [e, CatStartupCopy.Path.size]
  exact ⟨fit, hv.2⟩
def p76 : P := (.leaf (.write .b32 1047992 0))
def seed76 : S := (1047992,4,0)::seed75
theorem state_76 {found : Mem} (fr : CatLocale.Frames found)
    (fit : 1703936 ≤ (fr.snap 75).size)
    (h : Models (fr.snap 75) seed75.get) :
    1703936 ≤ (fr.snap 76).size ∧ Models (fr.snap 76) seed76.get := by
  have hv := CatStartupCopy.Snapshot.sound p76 (fr.snap 75) 1703936 seed75 seed76 fit h (by kernel_rfl)
  have e : fr.snap 76 = p76.effect (fr.snap 75) := rfl
  rw [e, CatStartupCopy.Path.size]
  exact ⟨fit, hv.2⟩
def p77 : P := (.leaf (.write .b32 1623456 4294967295))
def seed77 : S := (1623456,4,4294967295)::seed76
theorem state_77 {found : Mem} (fr : CatLocale.Frames found)
    (fit : 1703936 ≤ (fr.snap 76).size)
    (h : Models (fr.snap 76) seed76.get) :
    1703936 ≤ (fr.snap 77).size ∧ Models (fr.snap 77) seed77.get := by
  have hv := CatStartupCopy.Snapshot.sound p77 (fr.snap 76) 1703936 seed76 seed77 fit h (by kernel_rfl)
  have e : fr.snap 77 = p77.effect (fr.snap 76) := rfl
  rw [e, CatStartupCopy.Path.size]
  exact ⟨fit, hv.2⟩
def p78 : P := (.leaf (.write .b32 1623460 1))
def seed78 : S := (1623460,4,1)::seed77
theorem state_78 {found : Mem} (fr : CatLocale.Frames found)
    (fit : 1703936 ≤ (fr.snap 77).size)
    (h : Models (fr.snap 77) seed77.get) :
    1703936 ≤ (fr.snap 78).size ∧ Models (fr.snap 78) seed78.get := by
  have hv := CatStartupCopy.Snapshot.sound p78 (fr.snap 77) 1703936 seed77 seed78 fit h (by kernel_rfl)
  have e : fr.snap 78 = p78.effect (fr.snap 77) := rfl
  rw [e, CatStartupCopy.Path.size]
  exact ⟨fit, hv.2⟩
def p79 : P := (.leaf (.write .b64 1623464 4296592224))
def seed79 : S := (1623464,8,4296592224)::seed78
theorem state_79 {found : Mem} (fr : CatLocale.Frames found)
    (fit : 1703936 ≤ (fr.snap 78).size)
    (h : Models (fr.snap 78) seed78.get) :
    1703936 ≤ (fr.snap 79).size ∧ Models (fr.snap 79) seed79.get := by
  have hv := CatStartupCopy.Snapshot.sound p79 (fr.snap 78) 1703936 seed78 seed79 fit h (by kernel_rfl)
  have e : fr.snap 79 = p79.effect (fr.snap 78) := rfl
  rw [e, CatStartupCopy.Path.size]
  exact ⟨fit, hv.2⟩
def p80 : P := (.leaf (.write .b64 1623472 7120849618337796))
def seed80 : S := (1623472,8,7120849618337796)::seed79
theorem state_80 {found : Mem} (fr : CatLocale.Frames found)
    (fit : 1703936 ≤ (fr.snap 79).size)
    (h : Models (fr.snap 79) seed79.get) :
    1703936 ≤ (fr.snap 80).size ∧ Models (fr.snap 80) seed80.get := by
  have hv := CatStartupCopy.Snapshot.sound p80 (fr.snap 79) 1703936 seed79 seed80 fit h (by kernel_rfl)
  have e : fr.snap 80 = p80.effect (fr.snap 79) := rfl
  rw [e, CatStartupCopy.Path.size]
  exact ⟨fit, hv.2⟩
def p81 : P := (.leaf (.write .b64 1623480 121380070752258))
def seed81 : S := (1623480,8,121380070752258)::seed80
theorem state_81 {found : Mem} (fr : CatLocale.Frames found)
    (fit : 1703936 ≤ (fr.snap 80).size)
    (h : Models (fr.snap 80) seed80.get) :
    1703936 ≤ (fr.snap 81).size ∧ Models (fr.snap 81) seed81.get := by
  have hv := CatStartupCopy.Snapshot.sound p81 (fr.snap 80) 1703936 seed80 seed81 fit h (by kernel_rfl)
  have e : fr.snap 81 = p81.effect (fr.snap 80) := rfl
  rw [e, CatStartupCopy.Path.size]
  exact ⟨fit, hv.2⟩
def p82 : P := (.leaf (.write .b64 1623488 1095216660480))
def seed82 : S := (1623488,8,1095216660480)::seed81
theorem state_82 {found : Mem} (fr : CatLocale.Frames found)
    (fit : 1703936 ≤ (fr.snap 81).size)
    (h : Models (fr.snap 81) seed81.get) :
    1703936 ≤ (fr.snap 82).size ∧ Models (fr.snap 82) seed82.get := by
  have hv := CatStartupCopy.Snapshot.sound p82 (fr.snap 81) 1703936 seed81 seed82 fit h (by kernel_rfl)
  have e : fr.snap 82 = p82.effect (fr.snap 81) := rfl
  rw [e, CatStartupCopy.Path.size]
  exact ⟨fit, hv.2⟩
def p83 : P := (.leaf (.write .b64 1623496 21333))
def seed83 : S := (1623496,8,21333)::seed82
theorem state_83 {found : Mem} (fr : CatLocale.Frames found)
    (fit : 1703936 ≤ (fr.snap 82).size)
    (h : Models (fr.snap 82) seed82.get) :
    1703936 ≤ (fr.snap 83).size ∧ Models (fr.snap 83) seed83.get := by
  have hv := CatStartupCopy.Snapshot.sound p83 (fr.snap 82) 1703936 seed82 seed83 fit h (by kernel_rfl)
  have e : fr.snap 83 = p83.effect (fr.snap 82) := rfl
  rw [e, CatStartupCopy.Path.size]
  exact ⟨fit, hv.2⟩
def p84 : P := (.leaf (.write .b64 1623504 1047928))
def seed84 : S := (1623504,8,1047928)::seed83
theorem state_84 {found : Mem} (fr : CatLocale.Frames found)
    (fit : 1703936 ≤ (fr.snap 83).size)
    (h : Models (fr.snap 83) seed83.get) :
    1703936 ≤ (fr.snap 84).size ∧ Models (fr.snap 84) seed84.get := by
  have hv := CatStartupCopy.Snapshot.sound p84 (fr.snap 83) 1703936 seed83 seed84 fit h (by kernel_rfl)
  have e : fr.snap 84 = p84.effect (fr.snap 83) := rfl
  rw [e, CatStartupCopy.Path.size]
  exact ⟨fit, hv.2⟩
def p85 : P := (.leaf (.write .b64 1623512 0))
def seed85 : S := (1623512,8,0)::seed84
theorem state_85 {found : Mem} (fr : CatLocale.Frames found)
    (fit : 1703936 ≤ (fr.snap 84).size)
    (h : Models (fr.snap 84) seed84.get) :
    1703936 ≤ (fr.snap 85).size ∧ Models (fr.snap 85) seed85.get := by
  have hv := CatStartupCopy.Snapshot.sound p85 (fr.snap 84) 1703936 seed84 seed85 fit h (by kernel_rfl)
  have e : fr.snap 85 = p85.effect (fr.snap 84) := rfl
  rw [e, CatStartupCopy.Path.size]
  exact ⟨fit, hv.2⟩
def p86 : P := (.leaf (.write .b64 1623520 0))
def seed86 : S := (1623520,8,0)::seed85
theorem state_86 {found : Mem} (fr : CatLocale.Frames found)
    (fit : 1703936 ≤ (fr.snap 85).size)
    (h : Models (fr.snap 85) seed85.get) :
    1703936 ≤ (fr.snap 86).size ∧ Models (fr.snap 86) seed86.get := by
  have hv := CatStartupCopy.Snapshot.sound p86 (fr.snap 85) 1703936 seed85 seed86 fit h (by kernel_rfl)
  have e : fr.snap 86 = p86.effect (fr.snap 85) := rfl
  rw [e, CatStartupCopy.Path.size]
  exact ⟨fit, hv.2⟩
def p87 : P := (.leaf (.write .b64 1623528 545462508896))
def seed87 : S := (1623528,8,545462508896)::seed86
theorem state_87 {found : Mem} (fr : CatLocale.Frames found)
    (fit : 1703936 ≤ (fr.snap 86).size)
    (h : Models (fr.snap 86) seed86.get) :
    1703936 ≤ (fr.snap 87).size ∧ Models (fr.snap 87) seed87.get := by
  have hv := CatStartupCopy.Snapshot.sound p87 (fr.snap 86) 1703936 seed86 seed87 fit h (by kernel_rfl)
  have e : fr.snap 87 = p87.effect (fr.snap 86) := rfl
  rw [e, CatStartupCopy.Path.size]
  exact ⟨fit, hv.2⟩
def p88 : P := (.leaf (.write .b64 1623536 382252089367))
def seed88 : S := (1623536,8,382252089367)::seed87
theorem state_88 {found : Mem} (fr : CatLocale.Frames found)
    (fit : 1703936 ≤ (fr.snap 87).size)
    (h : Models (fr.snap 87) seed87.get) :
    1703936 ≤ (fr.snap 88).size ∧ Models (fr.snap 88) seed88.get := by
  have hv := CatStartupCopy.Snapshot.sound p88 (fr.snap 87) 1703936 seed87 seed88 fit h (by kernel_rfl)
  have e : fr.snap 88 = p88.effect (fr.snap 87) := rfl
  rw [e, CatStartupCopy.Path.size]
  exact ⟨fit, hv.2⟩
def p89 : P := (.leaf (.write .b64 1623544 0))
def seed89 : S := (1623544,8,0)::seed88
theorem state_89 {found : Mem} (fr : CatLocale.Frames found)
    (fit : 1703936 ≤ (fr.snap 88).size)
    (h : Models (fr.snap 88) seed88.get) :
    1703936 ≤ (fr.snap 89).size ∧ Models (fr.snap 89) seed89.get := by
  have hv := CatStartupCopy.Snapshot.sound p89 (fr.snap 88) 1703936 seed88 seed89 fit h (by kernel_rfl)
  have e : fr.snap 89 = p89.effect (fr.snap 88) := rfl
  rw [e, CatStartupCopy.Path.size]
  exact ⟨fit, hv.2⟩
def p90 : P := (.leaf (.write .b32 1623552 0))
def seed90 : S := (1623552,4,0)::seed89
theorem state_90 {found : Mem} (fr : CatLocale.Frames found)
    (fit : 1703936 ≤ (fr.snap 89).size)
    (h : Models (fr.snap 89) seed89.get) :
    1703936 ≤ (fr.snap 90).size ∧ Models (fr.snap 90) seed90.get := by
  have hv := CatStartupCopy.Snapshot.sound p90 (fr.snap 89) 1703936 seed89 seed90 fit h (by kernel_rfl)
  have e : fr.snap 90 = p90.effect (fr.snap 89) := rfl
  rw [e, CatStartupCopy.Path.size]
  exact ⟨fit, hv.2⟩
def p91 : P := (.leaf (.write .b32 1623556 4294967295))
def seed91 : S := (1623556,4,4294967295)::seed90
theorem state_91 {found : Mem} (fr : CatLocale.Frames found)
    (fit : 1703936 ≤ (fr.snap 90).size)
    (h : Models (fr.snap 90) seed90.get) :
    1703936 ≤ (fr.snap 91).size ∧ Models (fr.snap 91) seed91.get := by
  have hv := CatStartupCopy.Snapshot.sound p91 (fr.snap 90) 1703936 seed90 seed91 fit h (by kernel_rfl)
  have e : fr.snap 91 = p91.effect (fr.snap 90) := rfl
  rw [e, CatStartupCopy.Path.size]
  exact ⟨fit, hv.2⟩
def p92 : P := (.copy 1623560 1048288 92 0x18caa0000000040000000000000001000000030018ca600000000000000000000000000000000000000000000000030018ca60000000090000000000000000000000000000000000000000000000030018ca600000000900000003)
def seed92 : S := (1623560,92,0x18caa0000000040000000000000001000000030018ca600000000000000000000000000000000000000000000000030018ca60000000090000000000000000000000000000000000000000000000030018ca600000000900000003)::seed91
theorem state_92 {found : Mem} (fr : CatLocale.Frames found)
    (fit : 1703936 ≤ (fr.snap 91).size)
    (h : Models (fr.snap 91) seed91.get) :
    1703936 ≤ (fr.snap 92).size ∧ Models (fr.snap 92) seed92.get := by
  have hv := CatStartupCopy.Snapshot.sound p92 (fr.snap 91) 1703936 seed91 seed92 fit h (by kernel_rfl)
  have e : fr.snap 92 = p92.effect (fr.snap 91) := copyEffect (fr.snap 91) 1623560 1048288 92 0x18caa0000000040000000000000001000000030018ca600000000000000000000000000000000000000000000000030018ca60000000090000000000000000000000000000000000000000000000030018ca600000000900000003 (by omega) (by omega) hv.1
  rw [e, CatStartupCopy.Path.size]
  exact ⟨fit, hv.2⟩
def p93 : P := (.leaf (.write .b32 1623456 0))
def seed93 : S := (1623456,4,0)::seed92
theorem state_93 {found : Mem} (fr : CatLocale.Frames found)
    (fit : 1703936 ≤ (fr.snap 92).size)
    (h : Models (fr.snap 92) seed92.get) :
    1703936 ≤ (fr.snap 93).size ∧ Models (fr.snap 93) seed93.get := by
  have hv := CatStartupCopy.Snapshot.sound p93 (fr.snap 92) 1703936 seed92 seed93 fit h (by kernel_rfl)
  have e : fr.snap 93 = p93.effect (fr.snap 92) := rfl
  rw [e, CatStartupCopy.Path.size]
  exact ⟨fit, hv.2⟩
def p94 : P := (.leaf (.write .b32 1623952 4294967295))
def seed94 : S := (1623952,4,4294967295)::seed93
theorem state_94 {found : Mem} (fr : CatLocale.Frames found)
    (fit : 1703936 ≤ (fr.snap 93).size)
    (h : Models (fr.snap 93) seed93.get) :
    1703936 ≤ (fr.snap 94).size ∧ Models (fr.snap 94) seed94.get := by
  have hv := CatStartupCopy.Snapshot.sound p94 (fr.snap 93) 1703936 seed93 seed94 fit h (by kernel_rfl)
  have e : fr.snap 94 = p94.effect (fr.snap 93) := rfl
  rw [e, CatStartupCopy.Path.size]
  exact ⟨fit, hv.2⟩
def p95 : P := (.seq (.leaf (.write .b32 1624160 16)) (.seq (.leaf (.write .b32 1624700 19)) (.leaf (.write .b32 1624716 19))))
def seed95 : S := (1624716,4,19)::(1624700,4,19)::(1624160,4,16)::seed94
theorem state_95 {found : Mem} (fr : CatLocale.Frames found)
    (fit : 1703936 ≤ (fr.snap 94).size)
    (h : Models (fr.snap 94) seed94.get) :
    1703936 ≤ (fr.snap 95).size ∧ Models (fr.snap 95) seed95.get := by
  have hv := CatStartupCopy.Snapshot.sound p95 (fr.snap 94) 1703936 seed94 seed95 fit h (by kernel_rfl)
  have e : fr.snap 95 = p95.effect (fr.snap 94) := rfl
  rw [e, CatStartupCopy.Path.size]
  exact ⟨fit, hv.2⟩
def p96 : P := (.copy 1624704 1624688 3 0x746163)
def seed96 : S := (1624704,3,0x746163)::seed95
theorem state_96 {found : Mem} (fr : CatLocale.Frames found)
    (fit : 1703936 ≤ (fr.snap 95).size)
    (h : Models (fr.snap 95) seed95.get) :
    1703936 ≤ (fr.snap 96).size ∧ Models (fr.snap 96) seed96.get := by
  have hv := CatStartupCopy.Snapshot.sound p96 (fr.snap 95) 1703936 seed95 seed96 fit h (by kernel_rfl)
  have e : fr.snap 96 = p96.effect (fr.snap 95) := copyEffect (fr.snap 95) 1624704 1624688 3 0x746163 (by omega) (by omega) hv.1
  rw [e, CatStartupCopy.Path.size]
  exact ⟨fit, hv.2⟩
def p97 : P := (.leaf (.write .b32 1623956 1624704))
def seed97 : S := (1623956,4,1624704)::seed96
theorem state_97 {found : Mem} (fr : CatLocale.Frames found)
    (fit : 1703936 ≤ (fr.snap 96).size)
    (h : Models (fr.snap 96) seed96.get) :
    1703936 ≤ (fr.snap 97).size ∧ Models (fr.snap 97) seed97.get := by
  have hv := CatStartupCopy.Snapshot.sound p97 (fr.snap 96) 1703936 seed96 seed97 fit h (by kernel_rfl)
  have e : fr.snap 97 = p97.effect (fr.snap 96) := rfl
  rw [e, CatStartupCopy.Path.size]
  exact ⟨fit, hv.2⟩
def p98 : P := (.leaf (.write .b32 1623652 3))
def seed98 : S := (1623652,4,3)::seed97
theorem state_98 {found : Mem} (fr : CatLocale.Frames found)
    (fit : 1703936 ≤ (fr.snap 97).size)
    (h : Models (fr.snap 97) seed97.get) :
    1703936 ≤ (fr.snap 98).size ∧ Models (fr.snap 98) seed98.get := by
  have hv := CatStartupCopy.Snapshot.sound p98 (fr.snap 97) 1703936 seed97 seed98 fit h (by kernel_rfl)
  have e : fr.snap 98 = p98.effect (fr.snap 97) := rfl
  rw [e, CatStartupCopy.Path.size]
  exact ⟨fit, hv.2⟩
def p99 : P := (.leaf (.write .b32 1623960 3))
def seed99 : S := (1623960,4,3)::seed98
theorem state_99 {found : Mem} (fr : CatLocale.Frames found)
    (fit : 1703936 ≤ (fr.snap 98).size)
    (h : Models (fr.snap 98) seed98.get) :
    1703936 ≤ (fr.snap 99).size ∧ Models (fr.snap 99) seed99.get := by
  have hv := CatStartupCopy.Snapshot.sound p99 (fr.snap 98) 1703936 seed98 seed99 fit h (by kernel_rfl)
  have e : fr.snap 99 = p99.effect (fr.snap 98) := rfl
  rw [e, CatStartupCopy.Path.size]
  exact ⟨fit, hv.2⟩
def p100 : P := (.leaf (.write .b32 1048432 4294967295))
def seed100 : S := (1048432,4,4294967295)::seed99
theorem state_100 {found : Mem} (fr : CatLocale.Frames found)
    (fit : 1703936 ≤ (fr.snap 99).size)
    (h : Models (fr.snap 99) seed99.get) :
    1703936 ≤ (fr.snap 100).size ∧ Models (fr.snap 100) seed100.get := by
  have hv := CatStartupCopy.Snapshot.sound p100 (fr.snap 99) 1703936 seed99 seed100 fit h (by kernel_rfl)
  have e : fr.snap 100 = p100.effect (fr.snap 99) := rfl
  rw [e, CatStartupCopy.Path.size]
  exact ⟨fit, hv.2⟩
def p101 : P := (.leaf (.write .b32 1623952 0))
def seed101 : S := (1623952,4,0)::seed100
theorem state_101 {found : Mem} (fr : CatLocale.Frames found)
    (fit : 1703936 ≤ (fr.snap 100).size)
    (h : Models (fr.snap 100) seed100.get) :
    1703936 ≤ (fr.snap 101).size ∧ Models (fr.snap 101) seed101.get := by
  have hv := CatStartupCopy.Snapshot.sound p101 (fr.snap 100) 1703936 seed100 seed101 fit h (by kernel_rfl)
  have e : fr.snap 101 = p101.effect (fr.snap 100) := rfl
  rw [e, CatStartupCopy.Path.size]
  exact ⟨fit, hv.2⟩
def dropPath : P := (.seq (.seq (.seq (.leaf (.write .b32 1624924 34)) (.leaf (.write .b32 1624920 128))) (.seq (.leaf (.write .b32 1624796 129)) (.leaf (.write .b32 1624160 65552)))) (.seq (.seq (.leaf (.write .b32 1624340 1624792)) (.leaf (.write .b32 1624336 1624792))) (.seq (.leaf (.write .b32 1624804 1624328)) (.leaf (.write .b32 1624800 1624328)))))
def reservePath : P := (.seq (.seq (.leaf (.write .b32 1658988 19)) (.leaf (.write .b32 1659004 51))) (.seq (.leaf (.write .b32 1624168 0)) (.leaf (.write .b32 1624180 0))))
def callerPath : P := (.seq (.seq (.seq (.leaf (.write .b32 1659000 3)) (.leaf (.write .b32 1658996 1624688))) (.seq (.leaf (.write .b32 1658992 3)) (.leaf (.write .b32 1048532 1624748)))) (.seq (.seq (.leaf (.write .b32 1048528 1624748)) (.leaf (.write .b32 1048520 1))) (.seq (.leaf (.write .b32 1048516 1658992)) (.seq (.leaf (.write .b32 1048512 1658992)) (.leaf (.write .b32 1048524 1659004))))))
def dispatchPath : P := .seq dropPath (.seq reservePath callerPath)
def dispatchSeed : S := [(1048524,4,1659004), (1048512,4,1658992), (1048516,4,1658992), (1048520,4,1), (1048528,4,1624748), (1048532,4,1624748), (1658992,4,3), (1658996,4,1624688), (1659000,4,3), (1624180,4,0), (1624168,4,0), (1659004,4,51), (1658988,4,19), (1624800,4,1624328), (1624804,4,1624328), (1624336,4,1624792), (1624340,4,1624792), (1624160,4,65552), (1624796,4,129), (1624920,4,128), (1624924,4,34)] ++ seed101
private theorem word_eq (m : Mem) (a : Nat) (v : BitVec 32) (fit : a+4 ≤ m.size) :
    CatStartupPrefix.word m a v = m.write32 a v :=
  Option.some.inj ((CatStartupPrefix.wordStore m a v fit).symm.trans (Mem.store32_eq_some fit))
private theorem drop_eq (m : Mem) : CatLocaleDrop.result m = dropPath.effect m := by
  rfl
private theorem reserve_eq (m : Mem) : CatDispatchAllocation.reserved m = reservePath.effect m := by
  rfl
private theorem caller_eq (m : Mem) (fit : 1703936 ≤ m.size) :
    CatDefaultFlow.dispatchMemory m 1658992#32 1624688#32 3#32 1624748#32 1624748#32 = callerPath.effect m := by
  unfold CatDefaultFlow.dispatchMemory callerPath
  simp (disch := (simp only [Mem.size_write32, CatStartupPrefix.size_word]; omega)) only [CatStartupCopy.Path.effect, CatByteTrace.Path.effect,
    CatByteTrace.Width.write, BitVec.reduceToNat, BitVec.reduceAdd, Nat.reduceAdd, word_eq, Mem.size_write32]
  rw [word_eq m 1659000 3#32 (by omega)]
private theorem dispatch_eq (m : Mem) (fit : 1703936 ≤ m.size) :
    CatCommand.dispatch (CatLocaleDrop.result m) = dispatchPath.effect m := by
  unfold CatCommand.dispatch dispatchPath
  rw [drop_eq, reserve_eq]
  exact caller_eq _ (by rw [CatStartupCopy.Path.size, CatStartupCopy.Path.size]; exact fit)
theorem dispatch (m : Mem) (fit : 1703936 ≤ m.size) (h : Models m seed101.get) :
    Models (CatCommand.dispatch (CatLocaleDrop.result m)) dispatchSeed.get := by
  have hv := CatStartupCopy.Snapshot.sound dispatchPath m 1703936 seed101 dispatchSeed fit h (by kernel_rfl)
  exact (dispatch_eq m fit).symm ▸ hv.2
end CatCommandModeledTransferCore
