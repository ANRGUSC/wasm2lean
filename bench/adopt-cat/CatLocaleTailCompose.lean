/- Compose the finite checked locale memory trace with the exact
   caller timeline, with one lemma per transition. -/
import CatLocaleMid
import CatLocaleTailMemory
open Wasm2Lean Wasi
namespace CatLocaleTailCompose
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option Elab.async false
attribute [local irreducible] Mem.write8 Mem.write16 Mem.write32 Mem.write64 Mem.writeN Mem.copied Coreutils.module
abbrev P := CatStartupCopy.Path
abbrev S := CatByteTrace.Snapshot
def seed45 : S := CatLocaleTailMemory.seed
private theorem copyEffect (m : Mem) (d s n v : Nat) (hs : s+n ≤ m.size) (hd : d+n ≤ m.size)
    (h : m.copy d s n = some (m.writeN d n v)) : m.copied d s n = m.writeN d n v :=
  Option.some.inj ((Mem.copy_eq_some hs hd).symm.trans h)
private theorem read_load64_n36_9 (m : Mem) (fit : 1703936 ≤ m.size)
    (h : CatByteTrace.Models m seed45.get) : m.load64 1048196 = some 4296592224#64 :=
  CatByteTrace.Width.read_ok .b64 m 1048196 4296592224 (by simp only [CatByteTrace.Width.bytes]; omega)
    (CatByteTrace.readLE_ok h 1048196 8 4296592224 (by kernel_rfl))
private def p46 : P := (.leaf (.write .b64 1048048 4296592224))
private def seed46 : S := (1048048,8,4296592224)::seed45
private theorem state_46 {found : Mem} (fr : CatLocale.Frames found)
    (fit : 1703936 ≤ (fr.snap 45).size)
    (h : CatByteTrace.Models (fr.snap 45) seed45.get) :
    1703936 ≤ (fr.snap 46).size ∧ CatByteTrace.Models (fr.snap 46) seed46.get := by
  have hv := CatStartupCopy.Snapshot.sound p46 (fr.snap 45) 1703936 seed45 seed46 fit h (by kernel_rfl)
  have e : fr.snap 46 = p46.effect (fr.snap 45) := rfl
  rw [e, CatStartupCopy.Path.size]
  exact ⟨fit, hv.2⟩
private theorem read_load64_n36_11 (m : Mem) (fit : 1703936 ≤ m.size)
    (h : CatByteTrace.Models m seed46.get) : m.load64 1048204 = some 7120849618337796#64 :=
  CatByteTrace.Width.read_ok .b64 m 1048204 7120849618337796 (by simp only [CatByteTrace.Width.bytes]; omega)
    (CatByteTrace.readLE_ok h 1048204 8 7120849618337796 (by kernel_rfl))
private def p47 : P := (.leaf (.write .b64 1048056 7120849618337796))
private def seed47 : S := (1048056,8,7120849618337796)::seed46
private theorem state_47 {found : Mem} (fr : CatLocale.Frames found)
    (fit : 1703936 ≤ (fr.snap 46).size)
    (h : CatByteTrace.Models (fr.snap 46) seed46.get) :
    1703936 ≤ (fr.snap 47).size ∧ CatByteTrace.Models (fr.snap 47) seed47.get := by
  have hv := CatStartupCopy.Snapshot.sound p47 (fr.snap 46) 1703936 seed46 seed47 fit h (by kernel_rfl)
  have e : fr.snap 47 = p47.effect (fr.snap 46) := rfl
  rw [e, CatStartupCopy.Path.size]
  exact ⟨fit, hv.2⟩
private theorem read_load64_n36_13 (m : Mem) (fit : 1703936 ≤ m.size)
    (h : CatByteTrace.Models m seed47.get) : m.load64 1048212 = some 121380070752258#64 :=
  CatByteTrace.Width.read_ok .b64 m 1048212 121380070752258 (by simp only [CatByteTrace.Width.bytes]; omega)
    (CatByteTrace.readLE_ok h 1048212 8 121380070752258 (by kernel_rfl))
private def p48 : P := (.leaf (.write .b64 1048064 121380070752258))
private def seed48 : S := (1048064,8,121380070752258)::seed47
private theorem state_48 {found : Mem} (fr : CatLocale.Frames found)
    (fit : 1703936 ≤ (fr.snap 47).size)
    (h : CatByteTrace.Models (fr.snap 47) seed47.get) :
    1703936 ≤ (fr.snap 48).size ∧ CatByteTrace.Models (fr.snap 48) seed48.get := by
  have hv := CatStartupCopy.Snapshot.sound p48 (fr.snap 47) 1703936 seed47 seed48 fit h (by kernel_rfl)
  have e : fr.snap 48 = p48.effect (fr.snap 47) := rfl
  rw [e, CatStartupCopy.Path.size]
  exact ⟨fit, hv.2⟩
private theorem read_load64_n36_15 (m : Mem) (fit : 1703936 ≤ m.size)
    (h : CatByteTrace.Models m seed48.get) : m.load64 1048220 = some 1095216660480#64 :=
  CatByteTrace.Width.read_ok .b64 m 1048220 1095216660480 (by simp only [CatByteTrace.Width.bytes]; omega)
    (CatByteTrace.readLE_ok h 1048220 8 1095216660480 (by kernel_rfl))
private def p49 : P := (.leaf (.write .b64 1048072 1095216660480))
private def seed49 : S := (1048072,8,1095216660480)::seed48
private theorem state_49 {found : Mem} (fr : CatLocale.Frames found)
    (fit : 1703936 ≤ (fr.snap 48).size)
    (h : CatByteTrace.Models (fr.snap 48) seed48.get) :
    1703936 ≤ (fr.snap 49).size ∧ CatByteTrace.Models (fr.snap 49) seed49.get := by
  have hv := CatStartupCopy.Snapshot.sound p49 (fr.snap 48) 1703936 seed48 seed49 fit h (by kernel_rfl)
  have e : fr.snap 49 = p49.effect (fr.snap 48) := rfl
  rw [e, CatStartupCopy.Path.size]
  exact ⟨fit, hv.2⟩
private theorem read_load64_n36_17 (m : Mem) (fit : 1703936 ≤ m.size)
    (h : CatByteTrace.Models m seed49.get) : m.load64 1048228 = some 21333#64 :=
  CatByteTrace.Width.read_ok .b64 m 1048228 21333 (by simp only [CatByteTrace.Width.bytes]; omega)
    (CatByteTrace.readLE_ok h 1048228 8 21333 (by kernel_rfl))
private def p50 : P := (.leaf (.write .b64 1048080 21333))
private def seed50 : S := (1048080,8,21333)::seed49
private theorem state_50 {found : Mem} (fr : CatLocale.Frames found)
    (fit : 1703936 ≤ (fr.snap 49).size)
    (h : CatByteTrace.Models (fr.snap 49) seed49.get) :
    1703936 ≤ (fr.snap 50).size ∧ CatByteTrace.Models (fr.snap 50) seed50.get := by
  have hv := CatStartupCopy.Snapshot.sound p50 (fr.snap 49) 1703936 seed49 seed50 fit h (by kernel_rfl)
  have e : fr.snap 50 = p50.effect (fr.snap 49) := rfl
  rw [e, CatStartupCopy.Path.size]
  exact ⟨fit, hv.2⟩
private theorem read_load64_n36_19 (m : Mem) (fit : 1703936 ≤ m.size)
    (h : CatByteTrace.Models m seed50.get) : m.load64 1048236 = some 1047928#64 :=
  CatByteTrace.Width.read_ok .b64 m 1048236 1047928 (by simp only [CatByteTrace.Width.bytes]; omega)
    (CatByteTrace.readLE_ok h 1048236 8 1047928 (by kernel_rfl))
private def p51 : P := (.leaf (.write .b64 1048088 1047928))
private def seed51 : S := (1048088,8,1047928)::seed50
private theorem state_51 {found : Mem} (fr : CatLocale.Frames found)
    (fit : 1703936 ≤ (fr.snap 50).size)
    (h : CatByteTrace.Models (fr.snap 50) seed50.get) :
    1703936 ≤ (fr.snap 51).size ∧ CatByteTrace.Models (fr.snap 51) seed51.get := by
  have hv := CatStartupCopy.Snapshot.sound p51 (fr.snap 50) 1703936 seed50 seed51 fit h (by kernel_rfl)
  have e : fr.snap 51 = p51.effect (fr.snap 50) := rfl
  rw [e, CatStartupCopy.Path.size]
  exact ⟨fit, hv.2⟩
private theorem read_load32_n36_21 (m : Mem) (fit : 1703936 ≤ m.size)
    (h : CatByteTrace.Models m seed51.get) : m.load32 1048192 = some 1#32 :=
  CatByteTrace.Width.read_ok .b32 m 1048192 1 (by simp only [CatByteTrace.Width.bytes]; omega)
    (CatByteTrace.readLE_ok h 1048192 4 1 (by kernel_rfl))
private theorem read_load32_n37_0 (m : Mem) (fit : 1703936 ≤ m.size)
    (h : CatByteTrace.Models m seed51.get) : m.load32 1048284 = some 0#32 :=
  CatByteTrace.Width.read_ok .b32 m 1048284 0 (by simp only [CatByteTrace.Width.bytes]; omega)
    (CatByteTrace.readLE_ok h 1048284 4 0 (by kernel_rfl))
private def p52 : P := (.leaf (.write .b32 1048136 0))
private def seed52 : S := (1048136,4,0)::seed51
private theorem state_52 {found : Mem} (fr : CatLocale.Frames found)
    (fit : 1703936 ≤ (fr.snap 51).size)
    (h : CatByteTrace.Models (fr.snap 51) seed51.get) :
    1703936 ≤ (fr.snap 52).size ∧ CatByteTrace.Models (fr.snap 52) seed52.get := by
  have hv := CatStartupCopy.Snapshot.sound p52 (fr.snap 51) 1703936 seed51 seed52 fit h (by kernel_rfl)
  have e : fr.snap 52 = p52.effect (fr.snap 51) := rfl
  rw [e, CatStartupCopy.Path.size]
  exact ⟨fit, hv.2⟩
private theorem read_load64_n37_2 (m : Mem) (fit : 1703936 ≤ m.size)
    (h : CatByteTrace.Models m seed52.get) : m.load64 1048276 = some 0#64 :=
  CatByteTrace.Width.read_ok .b64 m 1048276 0 (by simp only [CatByteTrace.Width.bytes]; omega)
    (CatByteTrace.readLE_ok h 1048276 8 0 (by kernel_rfl))
private def p53 : P := (.leaf (.write .b64 1048128 0))
private def seed53 : S := (1048128,8,0)::seed52
private theorem state_53 {found : Mem} (fr : CatLocale.Frames found)
    (fit : 1703936 ≤ (fr.snap 52).size)
    (h : CatByteTrace.Models (fr.snap 52) seed52.get) :
    1703936 ≤ (fr.snap 53).size ∧ CatByteTrace.Models (fr.snap 53) seed53.get := by
  have hv := CatStartupCopy.Snapshot.sound p53 (fr.snap 52) 1703936 seed52 seed53 fit h (by kernel_rfl)
  have e : fr.snap 53 = p53.effect (fr.snap 52) := rfl
  rw [e, CatStartupCopy.Path.size]
  exact ⟨fit, hv.2⟩
private theorem read_load64_n37_4 (m : Mem) (fit : 1703936 ≤ m.size)
    (h : CatByteTrace.Models m seed53.get) : m.load64 1048268 = some 382252089367#64 :=
  CatByteTrace.Width.read_ok .b64 m 1048268 382252089367 (by simp only [CatByteTrace.Width.bytes]; omega)
    (CatByteTrace.readLE_ok h 1048268 8 382252089367 (by kernel_rfl))
private def p54 : P := (.leaf (.write .b64 1048120 382252089367))
private def seed54 : S := (1048120,8,382252089367)::seed53
private theorem state_54 {found : Mem} (fr : CatLocale.Frames found)
    (fit : 1703936 ≤ (fr.snap 53).size)
    (h : CatByteTrace.Models (fr.snap 53) seed53.get) :
    1703936 ≤ (fr.snap 54).size ∧ CatByteTrace.Models (fr.snap 54) seed54.get := by
  have hv := CatStartupCopy.Snapshot.sound p54 (fr.snap 53) 1703936 seed53 seed54 fit h (by kernel_rfl)
  have e : fr.snap 54 = p54.effect (fr.snap 53) := rfl
  rw [e, CatStartupCopy.Path.size]
  exact ⟨fit, hv.2⟩
private theorem read_load64_n37_6 (m : Mem) (fit : 1703936 ≤ m.size)
    (h : CatByteTrace.Models m seed54.get) : m.load64 1048260 = some 545462508896#64 :=
  CatByteTrace.Width.read_ok .b64 m 1048260 545462508896 (by simp only [CatByteTrace.Width.bytes]; omega)
    (CatByteTrace.readLE_ok h 1048260 8 545462508896 (by kernel_rfl))
private def p55 : P := (.leaf (.write .b64 1048112 545462508896))
private def seed55 : S := (1048112,8,545462508896)::seed54
private theorem state_55 {found : Mem} (fr : CatLocale.Frames found)
    (fit : 1703936 ≤ (fr.snap 54).size)
    (h : CatByteTrace.Models (fr.snap 54) seed54.get) :
    1703936 ≤ (fr.snap 55).size ∧ CatByteTrace.Models (fr.snap 55) seed55.get := by
  have hv := CatStartupCopy.Snapshot.sound p55 (fr.snap 54) 1703936 seed54 seed55 fit h (by kernel_rfl)
  have e : fr.snap 55 = p55.effect (fr.snap 54) := rfl
  rw [e, CatStartupCopy.Path.size]
  exact ⟨fit, hv.2⟩
private theorem read_load64_n37_8 (m : Mem) (fit : 1703936 ≤ m.size)
    (h : CatByteTrace.Models m seed55.get) : m.load64 1048252 = some 0#64 :=
  CatByteTrace.Width.read_ok .b64 m 1048252 0 (by simp only [CatByteTrace.Width.bytes]; omega)
    (CatByteTrace.readLE_ok h 1048252 8 0 (by kernel_rfl))
private def p56 : P := (.leaf (.write .b64 1048104 0))
private def seed56 : S := (1048104,8,0)::seed55
private theorem state_56 {found : Mem} (fr : CatLocale.Frames found)
    (fit : 1703936 ≤ (fr.snap 55).size)
    (h : CatByteTrace.Models (fr.snap 55) seed55.get) :
    1703936 ≤ (fr.snap 56).size ∧ CatByteTrace.Models (fr.snap 56) seed56.get := by
  have hv := CatStartupCopy.Snapshot.sound p56 (fr.snap 55) 1703936 seed55 seed56 fit h (by kernel_rfl)
  have e : fr.snap 56 = p56.effect (fr.snap 55) := rfl
  rw [e, CatStartupCopy.Path.size]
  exact ⟨fit, hv.2⟩
private theorem read_load64_n37_10 (m : Mem) (fit : 1703936 ≤ m.size)
    (h : CatByteTrace.Models m seed56.get) : m.load64 1048244 = some 0#64 :=
  CatByteTrace.Width.read_ok .b64 m 1048244 0 (by simp only [CatByteTrace.Width.bytes]; omega)
    (CatByteTrace.readLE_ok h 1048244 8 0 (by kernel_rfl))
private def p57 : P := (.leaf (.write .b64 1048096 0))
private def seed57 : S := (1048096,8,0)::seed56
private theorem state_57 {found : Mem} (fr : CatLocale.Frames found)
    (fit : 1703936 ≤ (fr.snap 56).size)
    (h : CatByteTrace.Models (fr.snap 56) seed56.get) :
    1703936 ≤ (fr.snap 57).size ∧ CatByteTrace.Models (fr.snap 57) seed57.get := by
  have hv := CatStartupCopy.Snapshot.sound p57 (fr.snap 56) 1703936 seed56 seed57 fit h (by kernel_rfl)
  have e : fr.snap 57 = p57.effect (fr.snap 56) := rfl
  rw [e, CatStartupCopy.Path.size]
  exact ⟨fit, hv.2⟩
private def p58 : P := (.leaf (.write .b64 1048144 4296592224))
private def seed58 : S := (1048144,8,4296592224)::seed57
private theorem state_58 {found : Mem} (fr : CatLocale.Frames found)
    (fit : 1703936 ≤ (fr.snap 57).size)
    (h : CatByteTrace.Models (fr.snap 57) seed57.get) :
    1703936 ≤ (fr.snap 58).size ∧ CatByteTrace.Models (fr.snap 58) seed58.get := by
  have hv := CatStartupCopy.Snapshot.sound p58 (fr.snap 57) 1703936 seed57 seed58 fit h (by kernel_rfl)
  have e : fr.snap 58 = p58.effect (fr.snap 57) := rfl
  rw [e, CatStartupCopy.Path.size]
  exact ⟨fit, hv.2⟩
private def p59 : P := (.leaf (.write .b64 1048152 7120849618337796))
private def seed59 : S := (1048152,8,7120849618337796)::seed58
private theorem state_59 {found : Mem} (fr : CatLocale.Frames found)
    (fit : 1703936 ≤ (fr.snap 58).size)
    (h : CatByteTrace.Models (fr.snap 58) seed58.get) :
    1703936 ≤ (fr.snap 59).size ∧ CatByteTrace.Models (fr.snap 59) seed59.get := by
  have hv := CatStartupCopy.Snapshot.sound p59 (fr.snap 58) 1703936 seed58 seed59 fit h (by kernel_rfl)
  have e : fr.snap 59 = p59.effect (fr.snap 58) := rfl
  rw [e, CatStartupCopy.Path.size]
  exact ⟨fit, hv.2⟩
private def p60 : P := (.leaf (.write .b64 1048160 121380070752258))
private def seed60 : S := (1048160,8,121380070752258)::seed59
private theorem state_60 {found : Mem} (fr : CatLocale.Frames found)
    (fit : 1703936 ≤ (fr.snap 59).size)
    (h : CatByteTrace.Models (fr.snap 59) seed59.get) :
    1703936 ≤ (fr.snap 60).size ∧ CatByteTrace.Models (fr.snap 60) seed60.get := by
  have hv := CatStartupCopy.Snapshot.sound p60 (fr.snap 59) 1703936 seed59 seed60 fit h (by kernel_rfl)
  have e : fr.snap 60 = p60.effect (fr.snap 59) := rfl
  rw [e, CatStartupCopy.Path.size]
  exact ⟨fit, hv.2⟩
private def p61 : P := (.leaf (.write .b64 1048168 1095216660480))
private def seed61 : S := (1048168,8,1095216660480)::seed60
private theorem state_61 {found : Mem} (fr : CatLocale.Frames found)
    (fit : 1703936 ≤ (fr.snap 60).size)
    (h : CatByteTrace.Models (fr.snap 60) seed60.get) :
    1703936 ≤ (fr.snap 61).size ∧ CatByteTrace.Models (fr.snap 61) seed61.get := by
  have hv := CatStartupCopy.Snapshot.sound p61 (fr.snap 60) 1703936 seed60 seed61 fit h (by kernel_rfl)
  have e : fr.snap 61 = p61.effect (fr.snap 60) := rfl
  rw [e, CatStartupCopy.Path.size]
  exact ⟨fit, hv.2⟩
private def p62 : P := (.leaf (.write .b64 1048176 21333))
private def seed62 : S := (1048176,8,21333)::seed61
private theorem state_62 {found : Mem} (fr : CatLocale.Frames found)
    (fit : 1703936 ≤ (fr.snap 61).size)
    (h : CatByteTrace.Models (fr.snap 61) seed61.get) :
    1703936 ≤ (fr.snap 62).size ∧ CatByteTrace.Models (fr.snap 62) seed62.get := by
  have hv := CatStartupCopy.Snapshot.sound p62 (fr.snap 61) 1703936 seed61 seed62 fit h (by kernel_rfl)
  have e : fr.snap 62 = p62.effect (fr.snap 61) := rfl
  rw [e, CatStartupCopy.Path.size]
  exact ⟨fit, hv.2⟩
private def p63 : P := (.leaf (.write .b64 1048184 1047928))
private def seed63 : S := (1048184,8,1047928)::seed62
private theorem state_63 {found : Mem} (fr : CatLocale.Frames found)
    (fit : 1703936 ≤ (fr.snap 62).size)
    (h : CatByteTrace.Models (fr.snap 62) seed62.get) :
    1703936 ≤ (fr.snap 63).size ∧ CatByteTrace.Models (fr.snap 63) seed63.get := by
  have hv := CatStartupCopy.Snapshot.sound p63 (fr.snap 62) 1703936 seed62 seed63 fit h (by kernel_rfl)
  have e : fr.snap 63 = p63.effect (fr.snap 62) := rfl
  rw [e, CatStartupCopy.Path.size]
  exact ⟨fit, hv.2⟩
private theorem read_load8_lang_1047856 (m : Mem) (fit : 1703936 ≤ m.size)
    (h : CatByteTrace.Models m seed63.get) : m.load8 1047856 = some 101#8 :=
  CatByteTrace.Width.read_ok .b8 m 1047856 101 (by simp only [CatByteTrace.Width.bytes]; omega)
    (CatByteTrace.readLE_ok h 1047856 1 101 (by kernel_rfl))
private theorem read_load8_lang_1047857 (m : Mem) (fit : 1703936 ≤ m.size)
    (h : CatByteTrace.Models m seed63.get) : m.load8 1047857 = some 110#8 :=
  CatByteTrace.Width.read_ok .b8 m 1047857 110 (by simp only [CatByteTrace.Width.bytes]; omega)
    (CatByteTrace.readLE_ok h 1047857 1 110 (by kernel_rfl))
private theorem read_load8_lang_1047858 (m : Mem) (fit : 1703936 ≤ m.size)
    (h : CatByteTrace.Models m seed63.get) : m.load8 1047858 = some 0#8 :=
  CatByteTrace.Width.read_ok .b8 m 1047858 0 (by simp only [CatByteTrace.Width.bytes]; omega)
    (CatByteTrace.readLE_ok h 1047858 1 0 (by kernel_rfl))
private theorem read_load8_lang_1047859 (m : Mem) (fit : 1703936 ≤ m.size)
    (h : CatByteTrace.Models m seed63.get) : m.load8 1047859 = some 0#8 :=
  CatByteTrace.Width.read_ok .b8 m 1047859 0 (by simp only [CatByteTrace.Width.bytes]; omega)
    (CatByteTrace.readLE_ok h 1047859 1 0 (by kernel_rfl))
private theorem read_load8_lang_1047860 (m : Mem) (fit : 1703936 ≤ m.size)
    (h : CatByteTrace.Models m seed63.get) : m.load8 1047860 = some 0#8 :=
  CatByteTrace.Width.read_ok .b8 m 1047860 0 (by simp only [CatByteTrace.Width.bytes]; omega)
    (CatByteTrace.readLE_ok h 1047860 1 0 (by kernel_rfl))
private theorem read_load8_lang_1047861 (m : Mem) (fit : 1703936 ≤ m.size)
    (h : CatByteTrace.Models m seed63.get) : m.load8 1047861 = some 0#8 :=
  CatByteTrace.Width.read_ok .b8 m 1047861 0 (by simp only [CatByteTrace.Width.bytes]; omega)
    (CatByteTrace.readLE_ok h 1047861 1 0 (by kernel_rfl))
private theorem read_load8_lang_1047862 (m : Mem) (fit : 1703936 ≤ m.size)
    (h : CatByteTrace.Models m seed63.get) : m.load8 1047862 = some 0#8 :=
  CatByteTrace.Width.read_ok .b8 m 1047862 0 (by simp only [CatByteTrace.Width.bytes]; omega)
    (CatByteTrace.readLE_ok h 1047862 1 0 (by kernel_rfl))
private theorem read_load8_lang_1047863 (m : Mem) (fit : 1703936 ≤ m.size)
    (h : CatByteTrace.Models m seed63.get) : m.load8 1047863 = some 0#8 :=
  CatByteTrace.Width.read_ok .b8 m 1047863 0 (by simp only [CatByteTrace.Width.bytes]; omega)
    (CatByteTrace.readLE_ok h 1047863 1 0 (by kernel_rfl))
private theorem read_load8_lang_1047864 (m : Mem) (fit : 1703936 ≤ m.size)
    (h : CatByteTrace.Models m seed63.get) : m.load8 1047864 = some 255#8 :=
  CatByteTrace.Width.read_ok .b8 m 1047864 255 (by simp only [CatByteTrace.Width.bytes]; omega)
    (CatByteTrace.readLE_ok h 1047864 1 255 (by kernel_rfl))
private theorem read_load8_lang_1047868 (m : Mem) (fit : 1703936 ≤ m.size)
    (h : CatByteTrace.Models m seed63.get) : m.load8 1047868 = some 85#8 :=
  CatByteTrace.Width.read_ok .b8 m 1047868 85 (by simp only [CatByteTrace.Width.bytes]; omega)
    (CatByteTrace.readLE_ok h 1047868 1 85 (by kernel_rfl))
private theorem read_load8_lang_1047869 (m : Mem) (fit : 1703936 ≤ m.size)
    (h : CatByteTrace.Models m seed63.get) : m.load8 1047869 = some 83#8 :=
  CatByteTrace.Width.read_ok .b8 m 1047869 83 (by simp only [CatByteTrace.Width.bytes]; omega)
    (CatByteTrace.readLE_ok h 1047869 1 83 (by kernel_rfl))
private theorem read_load8_lang_1047870 (m : Mem) (fit : 1703936 ≤ m.size)
    (h : CatByteTrace.Models m seed63.get) : m.load8 1047870 = some 0#8 :=
  CatByteTrace.Width.read_ok .b8 m 1047870 0 (by simp only [CatByteTrace.Width.bytes]; omega)
    (CatByteTrace.readLE_ok h 1047870 1 0 (by kernel_rfl))
private theorem read_load8_lang_1047871 (m : Mem) (fit : 1703936 ≤ m.size)
    (h : CatByteTrace.Models m seed63.get) : m.load8 1047871 = some 0#8 :=
  CatByteTrace.Width.read_ok .b8 m 1047871 0 (by simp only [CatByteTrace.Width.bytes]; omega)
    (CatByteTrace.readLE_ok h 1047871 1 0 (by kernel_rfl))
private theorem read_load32_lang_1047872 (m : Mem) (fit : 1703936 ≤ m.size)
    (h : CatByteTrace.Models m seed63.get) : m.load32 1047872 = some 0#32 :=
  CatByteTrace.Width.read_ok .b32 m 1047872 0 (by simp only [CatByteTrace.Width.bytes]; omega)
    (CatByteTrace.readLE_ok h 1047872 4 0 (by kernel_rfl))
private theorem read_load8_lang_1047928 (m : Mem) (fit : 1703936 ≤ m.size)
    (h : CatByteTrace.Models m seed63.get) : m.load8 1047928 = some 101#8 :=
  CatByteTrace.Width.read_ok .b8 m 1047928 101 (by simp only [CatByteTrace.Width.bytes]; omega)
    (CatByteTrace.readLE_ok h 1047928 1 101 (by kernel_rfl))
private theorem read_load8_lang_1047929 (m : Mem) (fit : 1703936 ≤ m.size)
    (h : CatByteTrace.Models m seed63.get) : m.load8 1047929 = some 110#8 :=
  CatByteTrace.Width.read_ok .b8 m 1047929 110 (by simp only [CatByteTrace.Width.bytes]; omega)
    (CatByteTrace.readLE_ok h 1047929 1 110 (by kernel_rfl))
private theorem read_load8_lang_1047930 (m : Mem) (fit : 1703936 ≤ m.size)
    (h : CatByteTrace.Models m seed63.get) : m.load8 1047930 = some 0#8 :=
  CatByteTrace.Width.read_ok .b8 m 1047930 0 (by simp only [CatByteTrace.Width.bytes]; omega)
    (CatByteTrace.readLE_ok h 1047930 1 0 (by kernel_rfl))
private theorem read_load8_lang_1047931 (m : Mem) (fit : 1703936 ≤ m.size)
    (h : CatByteTrace.Models m seed63.get) : m.load8 1047931 = some 0#8 :=
  CatByteTrace.Width.read_ok .b8 m 1047931 0 (by simp only [CatByteTrace.Width.bytes]; omega)
    (CatByteTrace.readLE_ok h 1047931 1 0 (by kernel_rfl))
private theorem read_load8_lang_1047932 (m : Mem) (fit : 1703936 ≤ m.size)
    (h : CatByteTrace.Models m seed63.get) : m.load8 1047932 = some 0#8 :=
  CatByteTrace.Width.read_ok .b8 m 1047932 0 (by simp only [CatByteTrace.Width.bytes]; omega)
    (CatByteTrace.readLE_ok h 1047932 1 0 (by kernel_rfl))
private theorem read_load8_lang_1047933 (m : Mem) (fit : 1703936 ≤ m.size)
    (h : CatByteTrace.Models m seed63.get) : m.load8 1047933 = some 0#8 :=
  CatByteTrace.Width.read_ok .b8 m 1047933 0 (by simp only [CatByteTrace.Width.bytes]; omega)
    (CatByteTrace.readLE_ok h 1047933 1 0 (by kernel_rfl))
private theorem read_load8_lang_1047934 (m : Mem) (fit : 1703936 ≤ m.size)
    (h : CatByteTrace.Models m seed63.get) : m.load8 1047934 = some 0#8 :=
  CatByteTrace.Width.read_ok .b8 m 1047934 0 (by simp only [CatByteTrace.Width.bytes]; omega)
    (CatByteTrace.readLE_ok h 1047934 1 0 (by kernel_rfl))
private theorem read_load8_lang_1047935 (m : Mem) (fit : 1703936 ≤ m.size)
    (h : CatByteTrace.Models m seed63.get) : m.load8 1047935 = some 0#8 :=
  CatByteTrace.Width.read_ok .b8 m 1047935 0 (by simp only [CatByteTrace.Width.bytes]; omega)
    (CatByteTrace.readLE_ok h 1047935 1 0 (by kernel_rfl))
private theorem read_load8_lang_1047936 (m : Mem) (fit : 1703936 ≤ m.size)
    (h : CatByteTrace.Models m seed63.get) : m.load8 1047936 = some 255#8 :=
  CatByteTrace.Width.read_ok .b8 m 1047936 255 (by simp only [CatByteTrace.Width.bytes]; omega)
    (CatByteTrace.readLE_ok h 1047936 1 255 (by kernel_rfl))
private theorem read_load8_lang_1047940 (m : Mem) (fit : 1703936 ≤ m.size)
    (h : CatByteTrace.Models m seed63.get) : m.load8 1047940 = some 85#8 :=
  CatByteTrace.Width.read_ok .b8 m 1047940 85 (by simp only [CatByteTrace.Width.bytes]; omega)
    (CatByteTrace.readLE_ok h 1047940 1 85 (by kernel_rfl))
private theorem read_load8_lang_1047941 (m : Mem) (fit : 1703936 ≤ m.size)
    (h : CatByteTrace.Models m seed63.get) : m.load8 1047941 = some 83#8 :=
  CatByteTrace.Width.read_ok .b8 m 1047941 83 (by simp only [CatByteTrace.Width.bytes]; omega)
    (CatByteTrace.readLE_ok h 1047941 1 83 (by kernel_rfl))
private theorem read_load8_lang_1047942 (m : Mem) (fit : 1703936 ≤ m.size)
    (h : CatByteTrace.Models m seed63.get) : m.load8 1047942 = some 0#8 :=
  CatByteTrace.Width.read_ok .b8 m 1047942 0 (by simp only [CatByteTrace.Width.bytes]; omega)
    (CatByteTrace.readLE_ok h 1047942 1 0 (by kernel_rfl))
private theorem read_load8_lang_1047943 (m : Mem) (fit : 1703936 ≤ m.size)
    (h : CatByteTrace.Models m seed63.get) : m.load8 1047943 = some 0#8 :=
  CatByteTrace.Width.read_ok .b8 m 1047943 0 (by simp only [CatByteTrace.Width.bytes]; omega)
    (CatByteTrace.readLE_ok h 1047943 1 0 (by kernel_rfl))
private theorem read_load32_lang_1047944 (m : Mem) (fit : 1703936 ≤ m.size)
    (h : CatByteTrace.Models m seed63.get) : m.load32 1047944 = some 0#32 :=
  CatByteTrace.Width.read_ok .b32 m 1047944 0 (by simp only [CatByteTrace.Width.bytes]; omega)
    (CatByteTrace.readLE_ok h 1047944 4 0 (by kernel_rfl))
private def p64 : P := .skip
private def seed64 : S := seed63
private theorem state_64 {found : Mem} (fr : CatLocale.Frames found)
    (fit : 1703936 ≤ (fr.snap 63).size)
    (h : CatByteTrace.Models (fr.snap 63) seed63.get) :
    1703936 ≤ (fr.snap 64).size ∧ CatByteTrace.Models (fr.snap 64) seed64.get := by
  have hv := CatStartupCopy.Snapshot.sound p64 (fr.snap 63) 1703936 seed63 seed64 fit h (by kernel_rfl)
  have e : fr.snap 64 = p64.effect (fr.snap 63) := rfl
  rw [e, CatStartupCopy.Path.size]
  exact ⟨fit, hv.2⟩
private def p65 : P := (.leaf (.write .b64 1048040 1047928))
private def seed65 : S := (1048040,8,1047928)::seed64
private theorem state_65 {found : Mem} (fr : CatLocale.Frames found)
    (fit : 1703936 ≤ (fr.snap 64).size)
    (h : CatByteTrace.Models (fr.snap 64) seed64.get) :
    1703936 ≤ (fr.snap 65).size ∧ CatByteTrace.Models (fr.snap 65) seed65.get := by
  have hv := CatStartupCopy.Snapshot.sound p65 (fr.snap 64) 1703936 seed64 seed65 fit h (by kernel_rfl)
  have e : fr.snap 65 = p65.effect (fr.snap 64) := rfl
  rw [e, CatStartupCopy.Path.size]
  exact ⟨fit, hv.2⟩
private def p66 : P := (.leaf (.write .b64 1048032 21333))
private def seed66 : S := (1048032,8,21333)::seed65
private theorem state_66 {found : Mem} (fr : CatLocale.Frames found)
    (fit : 1703936 ≤ (fr.snap 65).size)
    (h : CatByteTrace.Models (fr.snap 65) seed65.get) :
    1703936 ≤ (fr.snap 66).size ∧ CatByteTrace.Models (fr.snap 66) seed66.get := by
  have hv := CatStartupCopy.Snapshot.sound p66 (fr.snap 65) 1703936 seed65 seed66 fit h (by kernel_rfl)
  have e : fr.snap 66 = p66.effect (fr.snap 65) := rfl
  rw [e, CatStartupCopy.Path.size]
  exact ⟨fit, hv.2⟩
private def p67 : P := (.leaf (.write .b64 1048024 1095216660480))
private def seed67 : S := (1048024,8,1095216660480)::seed66
private theorem state_67 {found : Mem} (fr : CatLocale.Frames found)
    (fit : 1703936 ≤ (fr.snap 66).size)
    (h : CatByteTrace.Models (fr.snap 66) seed66.get) :
    1703936 ≤ (fr.snap 67).size ∧ CatByteTrace.Models (fr.snap 67) seed67.get := by
  have hv := CatStartupCopy.Snapshot.sound p67 (fr.snap 66) 1703936 seed66 seed67 fit h (by kernel_rfl)
  have e : fr.snap 67 = p67.effect (fr.snap 66) := rfl
  rw [e, CatStartupCopy.Path.size]
  exact ⟨fit, hv.2⟩
private def p68 : P := (.leaf (.write .b64 1048016 121380070752258))
private def seed68 : S := (1048016,8,121380070752258)::seed67
private theorem state_68 {found : Mem} (fr : CatLocale.Frames found)
    (fit : 1703936 ≤ (fr.snap 67).size)
    (h : CatByteTrace.Models (fr.snap 67) seed67.get) :
    1703936 ≤ (fr.snap 68).size ∧ CatByteTrace.Models (fr.snap 68) seed68.get := by
  have hv := CatStartupCopy.Snapshot.sound p68 (fr.snap 67) 1703936 seed67 seed68 fit h (by kernel_rfl)
  have e : fr.snap 68 = p68.effect (fr.snap 67) := rfl
  rw [e, CatStartupCopy.Path.size]
  exact ⟨fit, hv.2⟩
private def p69 : P := (.leaf (.write .b64 1048008 7120849618337796))
private def seed69 : S := (1048008,8,7120849618337796)::seed68
private theorem state_69 {found : Mem} (fr : CatLocale.Frames found)
    (fit : 1703936 ≤ (fr.snap 68).size)
    (h : CatByteTrace.Models (fr.snap 68) seed68.get) :
    1703936 ≤ (fr.snap 69).size ∧ CatByteTrace.Models (fr.snap 69) seed69.get := by
  have hv := CatStartupCopy.Snapshot.sound p69 (fr.snap 68) 1703936 seed68 seed69 fit h (by kernel_rfl)
  have e : fr.snap 69 = p69.effect (fr.snap 68) := rfl
  rw [e, CatStartupCopy.Path.size]
  exact ⟨fit, hv.2⟩
private def p70 : P := (.leaf (.write .b64 1048000 4296592224))
private def seed70 : S := (1048000,8,4296592224)::seed69
private theorem state_70 {found : Mem} (fr : CatLocale.Frames found)
    (fit : 1703936 ≤ (fr.snap 69).size)
    (h : CatByteTrace.Models (fr.snap 69) seed69.get) :
    1703936 ≤ (fr.snap 70).size ∧ CatByteTrace.Models (fr.snap 70) seed70.get := by
  have hv := CatStartupCopy.Snapshot.sound p70 (fr.snap 69) 1703936 seed69 seed70 fit h (by kernel_rfl)
  have e : fr.snap 70 = p70.effect (fr.snap 69) := rfl
  rw [e, CatStartupCopy.Path.size]
  exact ⟨fit, hv.2⟩
private def p71 : P := (.leaf (.write .b64 1047952 0))
private def seed71 : S := (1047952,8,0)::seed70
private theorem state_71 {found : Mem} (fr : CatLocale.Frames found)
    (fit : 1703936 ≤ (fr.snap 70).size)
    (h : CatByteTrace.Models (fr.snap 70) seed70.get) :
    1703936 ≤ (fr.snap 71).size ∧ CatByteTrace.Models (fr.snap 71) seed71.get := by
  have hv := CatStartupCopy.Snapshot.sound p71 (fr.snap 70) 1703936 seed70 seed71 fit h (by kernel_rfl)
  have e : fr.snap 71 = p71.effect (fr.snap 70) := rfl
  rw [e, CatStartupCopy.Path.size]
  exact ⟨fit, hv.2⟩
private def p72 : P := (.leaf (.write .b64 1047960 0))
private def seed72 : S := (1047960,8,0)::seed71
private theorem state_72 {found : Mem} (fr : CatLocale.Frames found)
    (fit : 1703936 ≤ (fr.snap 71).size)
    (h : CatByteTrace.Models (fr.snap 71) seed71.get) :
    1703936 ≤ (fr.snap 72).size ∧ CatByteTrace.Models (fr.snap 72) seed72.get := by
  have hv := CatStartupCopy.Snapshot.sound p72 (fr.snap 71) 1703936 seed71 seed72 fit h (by kernel_rfl)
  have e : fr.snap 72 = p72.effect (fr.snap 71) := rfl
  rw [e, CatStartupCopy.Path.size]
  exact ⟨fit, hv.2⟩
private def p73 : P := (.leaf (.write .b64 1047968 545462508896))
private def seed73 : S := (1047968,8,545462508896)::seed72
private theorem state_73 {found : Mem} (fr : CatLocale.Frames found)
    (fit : 1703936 ≤ (fr.snap 72).size)
    (h : CatByteTrace.Models (fr.snap 72) seed72.get) :
    1703936 ≤ (fr.snap 73).size ∧ CatByteTrace.Models (fr.snap 73) seed73.get := by
  have hv := CatStartupCopy.Snapshot.sound p73 (fr.snap 72) 1703936 seed72 seed73 fit h (by kernel_rfl)
  have e : fr.snap 73 = p73.effect (fr.snap 72) := rfl
  rw [e, CatStartupCopy.Path.size]
  exact ⟨fit, hv.2⟩
private def p74 : P := (.leaf (.write .b64 1047976 382252089367))
private def seed74 : S := (1047976,8,382252089367)::seed73
private theorem state_74 {found : Mem} (fr : CatLocale.Frames found)
    (fit : 1703936 ≤ (fr.snap 73).size)
    (h : CatByteTrace.Models (fr.snap 73) seed73.get) :
    1703936 ≤ (fr.snap 74).size ∧ CatByteTrace.Models (fr.snap 74) seed74.get := by
  have hv := CatStartupCopy.Snapshot.sound p74 (fr.snap 73) 1703936 seed73 seed74 fit h (by kernel_rfl)
  have e : fr.snap 74 = p74.effect (fr.snap 73) := rfl
  rw [e, CatStartupCopy.Path.size]
  exact ⟨fit, hv.2⟩
private def p75 : P := (.leaf (.write .b64 1047984 0))
private def seed75 : S := (1047984,8,0)::seed74
private theorem state_75 {found : Mem} (fr : CatLocale.Frames found)
    (fit : 1703936 ≤ (fr.snap 74).size)
    (h : CatByteTrace.Models (fr.snap 74) seed74.get) :
    1703936 ≤ (fr.snap 75).size ∧ CatByteTrace.Models (fr.snap 75) seed75.get := by
  have hv := CatStartupCopy.Snapshot.sound p75 (fr.snap 74) 1703936 seed74 seed75 fit h (by kernel_rfl)
  have e : fr.snap 75 = p75.effect (fr.snap 74) := rfl
  rw [e, CatStartupCopy.Path.size]
  exact ⟨fit, hv.2⟩
private def p76 : P := (.leaf (.write .b32 1047992 0))
private def seed76 : S := (1047992,4,0)::seed75
private theorem state_76 {found : Mem} (fr : CatLocale.Frames found)
    (fit : 1703936 ≤ (fr.snap 75).size)
    (h : CatByteTrace.Models (fr.snap 75) seed75.get) :
    1703936 ≤ (fr.snap 76).size ∧ CatByteTrace.Models (fr.snap 76) seed76.get := by
  have hv := CatStartupCopy.Snapshot.sound p76 (fr.snap 75) 1703936 seed75 seed76 fit h (by kernel_rfl)
  have e : fr.snap 76 = p76.effect (fr.snap 75) := rfl
  rw [e, CatStartupCopy.Path.size]
  exact ⟨fit, hv.2⟩
private theorem read_load32_n41_0 (m : Mem) (fit : 1703936 ≤ m.size)
    (h : CatByteTrace.Models m seed76.get) : m.load32 1623456 = some 0#32 :=
  CatByteTrace.Width.read_ok .b32 m 1623456 0 (by simp only [CatByteTrace.Width.bytes]; omega)
    (CatByteTrace.readLE_ok h 1623456 4 0 (by kernel_rfl))
private def p77 : P := (.leaf (.write .b32 1623456 4294967295))
private def seed77 : S := (1623456,4,4294967295)::seed76
private theorem state_77 {found : Mem} (fr : CatLocale.Frames found)
    (fit : 1703936 ≤ (fr.snap 76).size)
    (h : CatByteTrace.Models (fr.snap 76) seed76.get) :
    1703936 ≤ (fr.snap 77).size ∧ CatByteTrace.Models (fr.snap 77) seed77.get := by
  have hv := CatStartupCopy.Snapshot.sound p77 (fr.snap 76) 1703936 seed76 seed77 fit h (by kernel_rfl)
  have e : fr.snap 77 = p77.effect (fr.snap 76) := rfl
  rw [e, CatStartupCopy.Path.size]
  exact ⟨fit, hv.2⟩
private theorem read_load32_n41_2 (m : Mem) (fit : 1703936 ≤ m.size)
    (h : CatByteTrace.Models m seed77.get) : m.load32 1623460 = some 4294967295#32 :=
  CatByteTrace.Width.read_ok .b32 m 1623460 4294967295 (by simp only [CatByteTrace.Width.bytes]; omega)
    (CatByteTrace.readLE_ok h 1623460 4 4294967295 (by kernel_rfl))
private def p78 : P := (.leaf (.write .b32 1623460 1))
private def seed78 : S := (1623460,4,1)::seed77
private theorem state_78 {found : Mem} (fr : CatLocale.Frames found)
    (fit : 1703936 ≤ (fr.snap 77).size)
    (h : CatByteTrace.Models (fr.snap 77) seed77.get) :
    1703936 ≤ (fr.snap 78).size ∧ CatByteTrace.Models (fr.snap 78) seed78.get := by
  have hv := CatStartupCopy.Snapshot.sound p78 (fr.snap 77) 1703936 seed77 seed78 fit h (by kernel_rfl)
  have e : fr.snap 78 = p78.effect (fr.snap 77) := rfl
  rw [e, CatStartupCopy.Path.size]
  exact ⟨fit, hv.2⟩
private def p79 : P := (.leaf (.write .b64 1623464 4296592224))
private def seed79 : S := (1623464,8,4296592224)::seed78
private theorem state_79 {found : Mem} (fr : CatLocale.Frames found)
    (fit : 1703936 ≤ (fr.snap 78).size)
    (h : CatByteTrace.Models (fr.snap 78) seed78.get) :
    1703936 ≤ (fr.snap 79).size ∧ CatByteTrace.Models (fr.snap 79) seed79.get := by
  have hv := CatStartupCopy.Snapshot.sound p79 (fr.snap 78) 1703936 seed78 seed79 fit h (by kernel_rfl)
  have e : fr.snap 79 = p79.effect (fr.snap 78) := rfl
  rw [e, CatStartupCopy.Path.size]
  exact ⟨fit, hv.2⟩
private def p80 : P := (.leaf (.write .b64 1623472 7120849618337796))
private def seed80 : S := (1623472,8,7120849618337796)::seed79
private theorem state_80 {found : Mem} (fr : CatLocale.Frames found)
    (fit : 1703936 ≤ (fr.snap 79).size)
    (h : CatByteTrace.Models (fr.snap 79) seed79.get) :
    1703936 ≤ (fr.snap 80).size ∧ CatByteTrace.Models (fr.snap 80) seed80.get := by
  have hv := CatStartupCopy.Snapshot.sound p80 (fr.snap 79) 1703936 seed79 seed80 fit h (by kernel_rfl)
  have e : fr.snap 80 = p80.effect (fr.snap 79) := rfl
  rw [e, CatStartupCopy.Path.size]
  exact ⟨fit, hv.2⟩
private def p81 : P := (.leaf (.write .b64 1623480 121380070752258))
private def seed81 : S := (1623480,8,121380070752258)::seed80
private theorem state_81 {found : Mem} (fr : CatLocale.Frames found)
    (fit : 1703936 ≤ (fr.snap 80).size)
    (h : CatByteTrace.Models (fr.snap 80) seed80.get) :
    1703936 ≤ (fr.snap 81).size ∧ CatByteTrace.Models (fr.snap 81) seed81.get := by
  have hv := CatStartupCopy.Snapshot.sound p81 (fr.snap 80) 1703936 seed80 seed81 fit h (by kernel_rfl)
  have e : fr.snap 81 = p81.effect (fr.snap 80) := rfl
  rw [e, CatStartupCopy.Path.size]
  exact ⟨fit, hv.2⟩
private def p82 : P := (.leaf (.write .b64 1623488 1095216660480))
private def seed82 : S := (1623488,8,1095216660480)::seed81
private theorem state_82 {found : Mem} (fr : CatLocale.Frames found)
    (fit : 1703936 ≤ (fr.snap 81).size)
    (h : CatByteTrace.Models (fr.snap 81) seed81.get) :
    1703936 ≤ (fr.snap 82).size ∧ CatByteTrace.Models (fr.snap 82) seed82.get := by
  have hv := CatStartupCopy.Snapshot.sound p82 (fr.snap 81) 1703936 seed81 seed82 fit h (by kernel_rfl)
  have e : fr.snap 82 = p82.effect (fr.snap 81) := rfl
  rw [e, CatStartupCopy.Path.size]
  exact ⟨fit, hv.2⟩
private def p83 : P := (.leaf (.write .b64 1623496 21333))
private def seed83 : S := (1623496,8,21333)::seed82
private theorem state_83 {found : Mem} (fr : CatLocale.Frames found)
    (fit : 1703936 ≤ (fr.snap 82).size)
    (h : CatByteTrace.Models (fr.snap 82) seed82.get) :
    1703936 ≤ (fr.snap 83).size ∧ CatByteTrace.Models (fr.snap 83) seed83.get := by
  have hv := CatStartupCopy.Snapshot.sound p83 (fr.snap 82) 1703936 seed82 seed83 fit h (by kernel_rfl)
  have e : fr.snap 83 = p83.effect (fr.snap 82) := rfl
  rw [e, CatStartupCopy.Path.size]
  exact ⟨fit, hv.2⟩
private def p84 : P := (.leaf (.write .b64 1623504 1047928))
private def seed84 : S := (1623504,8,1047928)::seed83
private theorem state_84 {found : Mem} (fr : CatLocale.Frames found)
    (fit : 1703936 ≤ (fr.snap 83).size)
    (h : CatByteTrace.Models (fr.snap 83) seed83.get) :
    1703936 ≤ (fr.snap 84).size ∧ CatByteTrace.Models (fr.snap 84) seed84.get := by
  have hv := CatStartupCopy.Snapshot.sound p84 (fr.snap 83) 1703936 seed83 seed84 fit h (by kernel_rfl)
  have e : fr.snap 84 = p84.effect (fr.snap 83) := rfl
  rw [e, CatStartupCopy.Path.size]
  exact ⟨fit, hv.2⟩
private def p85 : P := (.leaf (.write .b64 1623512 0))
private def seed85 : S := (1623512,8,0)::seed84
private theorem state_85 {found : Mem} (fr : CatLocale.Frames found)
    (fit : 1703936 ≤ (fr.snap 84).size)
    (h : CatByteTrace.Models (fr.snap 84) seed84.get) :
    1703936 ≤ (fr.snap 85).size ∧ CatByteTrace.Models (fr.snap 85) seed85.get := by
  have hv := CatStartupCopy.Snapshot.sound p85 (fr.snap 84) 1703936 seed84 seed85 fit h (by kernel_rfl)
  have e : fr.snap 85 = p85.effect (fr.snap 84) := rfl
  rw [e, CatStartupCopy.Path.size]
  exact ⟨fit, hv.2⟩
private def p86 : P := (.leaf (.write .b64 1623520 0))
private def seed86 : S := (1623520,8,0)::seed85
private theorem state_86 {found : Mem} (fr : CatLocale.Frames found)
    (fit : 1703936 ≤ (fr.snap 85).size)
    (h : CatByteTrace.Models (fr.snap 85) seed85.get) :
    1703936 ≤ (fr.snap 86).size ∧ CatByteTrace.Models (fr.snap 86) seed86.get := by
  have hv := CatStartupCopy.Snapshot.sound p86 (fr.snap 85) 1703936 seed85 seed86 fit h (by kernel_rfl)
  have e : fr.snap 86 = p86.effect (fr.snap 85) := rfl
  rw [e, CatStartupCopy.Path.size]
  exact ⟨fit, hv.2⟩
private def p87 : P := (.leaf (.write .b64 1623528 545462508896))
private def seed87 : S := (1623528,8,545462508896)::seed86
private theorem state_87 {found : Mem} (fr : CatLocale.Frames found)
    (fit : 1703936 ≤ (fr.snap 86).size)
    (h : CatByteTrace.Models (fr.snap 86) seed86.get) :
    1703936 ≤ (fr.snap 87).size ∧ CatByteTrace.Models (fr.snap 87) seed87.get := by
  have hv := CatStartupCopy.Snapshot.sound p87 (fr.snap 86) 1703936 seed86 seed87 fit h (by kernel_rfl)
  have e : fr.snap 87 = p87.effect (fr.snap 86) := rfl
  rw [e, CatStartupCopy.Path.size]
  exact ⟨fit, hv.2⟩
private def p88 : P := (.leaf (.write .b64 1623536 382252089367))
private def seed88 : S := (1623536,8,382252089367)::seed87
private theorem state_88 {found : Mem} (fr : CatLocale.Frames found)
    (fit : 1703936 ≤ (fr.snap 87).size)
    (h : CatByteTrace.Models (fr.snap 87) seed87.get) :
    1703936 ≤ (fr.snap 88).size ∧ CatByteTrace.Models (fr.snap 88) seed88.get := by
  have hv := CatStartupCopy.Snapshot.sound p88 (fr.snap 87) 1703936 seed87 seed88 fit h (by kernel_rfl)
  have e : fr.snap 88 = p88.effect (fr.snap 87) := rfl
  rw [e, CatStartupCopy.Path.size]
  exact ⟨fit, hv.2⟩
private def p89 : P := (.leaf (.write .b64 1623544 0))
private def seed89 : S := (1623544,8,0)::seed88
private theorem state_89 {found : Mem} (fr : CatLocale.Frames found)
    (fit : 1703936 ≤ (fr.snap 88).size)
    (h : CatByteTrace.Models (fr.snap 88) seed88.get) :
    1703936 ≤ (fr.snap 89).size ∧ CatByteTrace.Models (fr.snap 89) seed89.get := by
  have hv := CatStartupCopy.Snapshot.sound p89 (fr.snap 88) 1703936 seed88 seed89 fit h (by kernel_rfl)
  have e : fr.snap 89 = p89.effect (fr.snap 88) := rfl
  rw [e, CatStartupCopy.Path.size]
  exact ⟨fit, hv.2⟩
private def p90 : P := (.leaf (.write .b32 1623552 0))
private def seed90 : S := (1623552,4,0)::seed89
private theorem state_90 {found : Mem} (fr : CatLocale.Frames found)
    (fit : 1703936 ≤ (fr.snap 89).size)
    (h : CatByteTrace.Models (fr.snap 89) seed89.get) :
    1703936 ≤ (fr.snap 90).size ∧ CatByteTrace.Models (fr.snap 90) seed90.get := by
  have hv := CatStartupCopy.Snapshot.sound p90 (fr.snap 89) 1703936 seed89 seed90 fit h (by kernel_rfl)
  have e : fr.snap 90 = p90.effect (fr.snap 89) := rfl
  rw [e, CatStartupCopy.Path.size]
  exact ⟨fit, hv.2⟩
private def p91 : P := (.leaf (.write .b32 1623556 4294967295))
private def seed91 : S := (1623556,4,4294967295)::seed90
private theorem state_91 {found : Mem} (fr : CatLocale.Frames found)
    (fit : 1703936 ≤ (fr.snap 90).size)
    (h : CatByteTrace.Models (fr.snap 90) seed90.get) :
    1703936 ≤ (fr.snap 91).size ∧ CatByteTrace.Models (fr.snap 91) seed91.get := by
  have hv := CatStartupCopy.Snapshot.sound p91 (fr.snap 90) 1703936 seed90 seed91 fit h (by kernel_rfl)
  have e : fr.snap 91 = p91.effect (fr.snap 90) := rfl
  rw [e, CatStartupCopy.Path.size]
  exact ⟨fit, hv.2⟩
private def p92 : P := (.copy 1623560 1048288 92 0x18caa0000000040000000000000001000000030018ca600000000000000000000000000000000000000000000000030018ca60000000090000000000000000000000000000000000000000000000030018ca600000000900000003)
private def seed92 : S := (1623560,92,0x18caa0000000040000000000000001000000030018ca600000000000000000000000000000000000000000000000030018ca60000000090000000000000000000000000000000000000000000000030018ca600000000900000003)::seed91
private theorem state_92 {found : Mem} (fr : CatLocale.Frames found)
    (fit : 1703936 ≤ (fr.snap 91).size)
    (h : CatByteTrace.Models (fr.snap 91) seed91.get) :
    1703936 ≤ (fr.snap 92).size ∧ CatByteTrace.Models (fr.snap 92) seed92.get := by
  have hv := CatStartupCopy.Snapshot.sound p92 (fr.snap 91) 1703936 seed91 seed92 fit h (by kernel_rfl)
  have e : fr.snap 92 = p92.effect (fr.snap 91) := copyEffect (fr.snap 91) 1623560 1048288 92 0x18caa0000000040000000000000001000000030018ca600000000000000000000000000000000000000000000000030018ca60000000090000000000000000000000000000000000000000000000030018ca600000000900000003 (by omega) (by omega) hv.1
  rw [e, CatStartupCopy.Path.size]
  exact ⟨fit, hv.2⟩
private def p93 : P := (.leaf (.write .b32 1623456 0))
private def seed93 : S := (1623456,4,0)::seed92
private theorem state_93 {found : Mem} (fr : CatLocale.Frames found)
    (fit : 1703936 ≤ (fr.snap 92).size)
    (h : CatByteTrace.Models (fr.snap 92) seed92.get) :
    1703936 ≤ (fr.snap 93).size ∧ CatByteTrace.Models (fr.snap 93) seed93.get := by
  have hv := CatStartupCopy.Snapshot.sound p93 (fr.snap 92) 1703936 seed92 seed93 fit h (by kernel_rfl)
  have e : fr.snap 93 = p93.effect (fr.snap 92) := rfl
  rw [e, CatStartupCopy.Path.size]
  exact ⟨fit, hv.2⟩
private theorem read_load32_n43_29 (m : Mem) (fit : 1703936 ≤ m.size)
    (h : CatByteTrace.Models m seed93.get) : m.load32 1047944 = some 0#32 :=
  CatByteTrace.Width.read_ok .b32 m 1047944 0 (by simp only [CatByteTrace.Width.bytes]; omega)
    (CatByteTrace.readLE_ok h 1047944 4 0 (by kernel_rfl))
private theorem read_load32_n46_0 (m : Mem) (fit : 1703936 ≤ m.size)
    (h : CatByteTrace.Models m seed93.get) : m.load32 1623952 = some 0#32 :=
  CatByteTrace.Width.read_ok .b32 m 1623952 0 (by simp only [CatByteTrace.Width.bytes]; omega)
    (CatByteTrace.readLE_ok h 1623952 4 0 (by kernel_rfl))
private theorem read_load32_n49_0 (m : Mem) (fit : 1703936 ≤ m.size)
    (h : CatByteTrace.Models m seed93.get) : m.load32 1047804 = some 3#32 :=
  CatByteTrace.Width.read_ok .b32 m 1047804 3 (by simp only [CatByteTrace.Width.bytes]; omega)
    (CatByteTrace.readLE_ok h 1047804 4 3 (by kernel_rfl))
private theorem read_load32_n49_1 (m : Mem) (fit : 1703936 ≤ m.size)
    (h : CatByteTrace.Models m seed93.get) : m.load32 1047800 = some 1624688#32 :=
  CatByteTrace.Width.read_ok .b32 m 1047800 1624688 (by simp only [CatByteTrace.Width.bytes]; omega)
    (CatByteTrace.readLE_ok h 1047800 4 1624688 (by kernel_rfl))
private def p94 : P := (.leaf (.write .b32 1623952 4294967295))
private def seed94 : S := (1623952,4,4294967295)::seed93
private theorem state_94 {found : Mem} (fr : CatLocale.Frames found)
    (fit : 1703936 ≤ (fr.snap 93).size)
    (h : CatByteTrace.Models (fr.snap 93) seed93.get) :
    1703936 ≤ (fr.snap 94).size ∧ CatByteTrace.Models (fr.snap 94) seed94.get := by
  have hv := CatStartupCopy.Snapshot.sound p94 (fr.snap 93) 1703936 seed93 seed94 fit h (by kernel_rfl)
  have e : fr.snap 94 = p94.effect (fr.snap 93) := rfl
  rw [e, CatStartupCopy.Path.size]
  exact ⟨fit, hv.2⟩
private theorem read_loadVictimSize (m : Mem) (fit : 1703936 ≤ m.size)
    (h : CatByteTrace.Models m seed94.get) : m.load32 1624168 = some 16#32 :=
  CatByteTrace.Width.read_ok .b32 m 1624168 16 (by simp only [CatByteTrace.Width.bytes]; omega)
    (CatByteTrace.readLE_ok h 1624168 4 16 (by kernel_rfl))
private theorem read_loadVictim (m : Mem) (fit : 1703936 ≤ m.size)
    (h : CatByteTrace.Models m seed94.get) : m.load32 1624180 = some 1658984#32 :=
  CatByteTrace.Width.read_ok .b32 m 1624180 1658984 (by simp only [CatByteTrace.Width.bytes]; omega)
    (CatByteTrace.readLE_ok h 1624180 4 1658984 (by kernel_rfl))
private theorem read_loadNext (m : Mem) (fit : 1703936 ≤ m.size)
    (h : CatByteTrace.Models m seed94.get) : m.load32 1659004 = some 50#32 :=
  CatByteTrace.Width.read_ok .b32 m 1659004 50 (by simp only [CatByteTrace.Width.bytes]; omega)
    (CatByteTrace.readLE_ok h 1659004 4 50 (by kernel_rfl))
private theorem read_alloc_top (m : Mem) (fit : 1703936 ≤ m.size)
    (h : CatByteTrace.Models m seed94.get) : m.load32 1624184 = some 1668136#32 :=
  CatByteTrace.Width.read_ok .b32 m 1624184 1668136 (by simp only [CatByteTrace.Width.bytes]; omega)
    (CatByteTrace.readLE_ok h 1624184 4 1668136 (by kernel_rfl))
private theorem read_alloc_bitmap (m : Mem) (fit : 1703936 ≤ m.size)
    (h : CatByteTrace.Models m seed94.get) : m.load32 1624160 = some 20#32 :=
  CatByteTrace.Width.read_ok .b32 m 1624160 20 (by simp only [CatByteTrace.Width.bytes]; omega)
    (CatByteTrace.readLE_ok h 1624160 4 20 (by kernel_rfl))
private theorem read_alloc_head (m : Mem) (fit : 1703936 ≤ m.size)
    (h : CatByteTrace.Models m seed94.get) : m.load32 1624224 = some 1624696#32 :=
  CatByteTrace.Width.read_ok .b32 m 1624224 1624696 (by simp only [CatByteTrace.Width.bytes]; omega)
    (CatByteTrace.readLE_ok h 1624224 4 1624696 (by kernel_rfl))
private theorem read_alloc_link (m : Mem) (fit : 1703936 ≤ m.size)
    (h : CatByteTrace.Models m seed94.get) : m.load32 1624704 = some 1624216#32 :=
  CatByteTrace.Width.read_ok .b32 m 1624704 1624216 (by simp only [CatByteTrace.Width.bytes]; omega)
    (CatByteTrace.readLE_ok h 1624704 4 1624216 (by kernel_rfl))
private theorem read_alloc_next (m : Mem) (fit : 1703936 ≤ m.size)
    (h : CatByteTrace.Models m seed94.get) : m.load32 1624716 = some 18#32 :=
  CatByteTrace.Width.read_ok .b32 m 1624716 18 (by simp only [CatByteTrace.Width.bytes]; omega)
    (CatByteTrace.readLE_ok h 1624716 4 18 (by kernel_rfl))
private def p95 : P := (.seq (.leaf (.write .b32 1624160 16)) (.seq (.leaf (.write .b32 1624700 19)) (.leaf (.write .b32 1624716 19))))
private def seed95 : S := (1624716,4,19)::(1624700,4,19)::(1624160,4,16)::seed94
private theorem state_95 {found : Mem} (fr : CatLocale.Frames found)
    (fit : 1703936 ≤ (fr.snap 94).size)
    (h : CatByteTrace.Models (fr.snap 94) seed94.get) :
    1703936 ≤ (fr.snap 95).size ∧ CatByteTrace.Models (fr.snap 95) seed95.get := by
  have hv := CatStartupCopy.Snapshot.sound p95 (fr.snap 94) 1703936 seed94 seed95 fit h (by kernel_rfl)
  have e : fr.snap 95 = p95.effect (fr.snap 94) := rfl
  rw [e, CatStartupCopy.Path.size]
  exact ⟨fit, hv.2⟩
private def p96 : P := (.copy 1624704 1624688 3 0x746163)
private def seed96 : S := (1624704,3,0x746163)::seed95
private theorem state_96 {found : Mem} (fr : CatLocale.Frames found)
    (fit : 1703936 ≤ (fr.snap 95).size)
    (h : CatByteTrace.Models (fr.snap 95) seed95.get) :
    1703936 ≤ (fr.snap 96).size ∧ CatByteTrace.Models (fr.snap 96) seed96.get := by
  have hv := CatStartupCopy.Snapshot.sound p96 (fr.snap 95) 1703936 seed95 seed96 fit h (by kernel_rfl)
  have e : fr.snap 96 = p96.effect (fr.snap 95) := copyEffect (fr.snap 95) 1624704 1624688 3 0x746163 (by omega) (by omega) hv.1
  rw [e, CatStartupCopy.Path.size]
  exact ⟨fit, hv.2⟩
private theorem read_load32_n52_0 (m : Mem) (fit : 1703936 ≤ m.size)
    (h : CatByteTrace.Models m seed96.get) : m.load32 1623652 = some 4294967295#32 :=
  CatByteTrace.Width.read_ok .b32 m 1623652 4294967295 (by simp only [CatByteTrace.Width.bytes]; omega)
    (CatByteTrace.readLE_ok h 1623652 4 4294967295 (by kernel_rfl))
private def p97 : P := (.leaf (.write .b32 1623956 1624704))
private def seed97 : S := (1623956,4,1624704)::seed96
private theorem state_97 {found : Mem} (fr : CatLocale.Frames found)
    (fit : 1703936 ≤ (fr.snap 96).size)
    (h : CatByteTrace.Models (fr.snap 96) seed96.get) :
    1703936 ≤ (fr.snap 97).size ∧ CatByteTrace.Models (fr.snap 97) seed97.get := by
  have hv := CatStartupCopy.Snapshot.sound p97 (fr.snap 96) 1703936 seed96 seed97 fit h (by kernel_rfl)
  have e : fr.snap 97 = p97.effect (fr.snap 96) := rfl
  rw [e, CatStartupCopy.Path.size]
  exact ⟨fit, hv.2⟩
private def p98 : P := (.leaf (.write .b32 1623652 3))
private def seed98 : S := (1623652,4,3)::seed97
private theorem state_98 {found : Mem} (fr : CatLocale.Frames found)
    (fit : 1703936 ≤ (fr.snap 97).size)
    (h : CatByteTrace.Models (fr.snap 97) seed97.get) :
    1703936 ≤ (fr.snap 98).size ∧ CatByteTrace.Models (fr.snap 98) seed98.get := by
  have hv := CatStartupCopy.Snapshot.sound p98 (fr.snap 97) 1703936 seed97 seed98 fit h (by kernel_rfl)
  have e : fr.snap 98 = p98.effect (fr.snap 97) := rfl
  rw [e, CatStartupCopy.Path.size]
  exact ⟨fit, hv.2⟩
private def p99 : P := (.leaf (.write .b32 1623960 3))
private def seed99 : S := (1623960,4,3)::seed98
private theorem state_99 {found : Mem} (fr : CatLocale.Frames found)
    (fit : 1703936 ≤ (fr.snap 98).size)
    (h : CatByteTrace.Models (fr.snap 98) seed98.get) :
    1703936 ≤ (fr.snap 99).size ∧ CatByteTrace.Models (fr.snap 99) seed99.get := by
  have hv := CatStartupCopy.Snapshot.sound p99 (fr.snap 98) 1703936 seed98 seed99 fit h (by kernel_rfl)
  have e : fr.snap 99 = p99.effect (fr.snap 98) := rfl
  rw [e, CatStartupCopy.Path.size]
  exact ⟨fit, hv.2⟩
private def p100 : P := (.leaf (.write .b32 1048432 4294967295))
private def seed100 : S := (1048432,4,4294967295)::seed99
private theorem state_100 {found : Mem} (fr : CatLocale.Frames found)
    (fit : 1703936 ≤ (fr.snap 99).size)
    (h : CatByteTrace.Models (fr.snap 99) seed99.get) :
    1703936 ≤ (fr.snap 100).size ∧ CatByteTrace.Models (fr.snap 100) seed100.get := by
  have hv := CatStartupCopy.Snapshot.sound p100 (fr.snap 99) 1703936 seed99 seed100 fit h (by kernel_rfl)
  have e : fr.snap 100 = p100.effect (fr.snap 99) := rfl
  rw [e, CatStartupCopy.Path.size]
  exact ⟨fit, hv.2⟩
private def p101 : P := (.leaf (.write .b32 1623952 0))
private def seed101 : S := (1623952,4,0)::seed100
private theorem state_101 {found : Mem} (fr : CatLocale.Frames found)
    (fit : 1703936 ≤ (fr.snap 100).size)
    (h : CatByteTrace.Models (fr.snap 100) seed100.get) :
    1703936 ≤ (fr.snap 101).size ∧ CatByteTrace.Models (fr.snap 101) seed101.get := by
  have hv := CatStartupCopy.Snapshot.sound p101 (fr.snap 100) 1703936 seed100 seed101 fit h (by kernel_rfl)
  have e : fr.snap 101 = p101.effect (fr.snap 100) := rfl
  rw [e, CatStartupCopy.Path.size]
  exact ⟨fit, hv.2⟩
private theorem read_load32_n56_5 (m : Mem) (fit : 1703936 ≤ m.size)
    (h : CatByteTrace.Models m seed101.get) : m.load32 1047872 = some 0#32 :=
  CatByteTrace.Width.read_ok .b32 m 1047872 0 (by simp only [CatByteTrace.Width.bytes]; omega)
    (CatByteTrace.readLE_ok h 1047872 4 0 (by kernel_rfl))
private theorem read_drop_tag (m : Mem) (fit : 1703936 ≤ m.size)
    (h : CatByteTrace.Models m seed101.get) : m.load32 1047808 = some 7#32 :=
  CatByteTrace.Width.read_ok .b32 m 1047808 7 (by simp only [CatByteTrace.Width.bytes]; omega)
    (CatByteTrace.readLE_ok h 1047808 4 7 (by kernel_rfl))
private theorem read_drop_cap (m : Mem) (fit : 1703936 ≤ m.size)
    (h : CatByteTrace.Models m seed101.get) : m.load32 1047812 = some 124#32 :=
  CatByteTrace.Width.read_ok .b32 m 1047812 124 (by simp only [CatByteTrace.Width.bytes]; omega)
    (CatByteTrace.readLE_ok h 1047812 4 124 (by kernel_rfl))
private theorem read_drop_ptr (m : Mem) (fit : 1703936 ≤ m.size)
    (h : CatByteTrace.Models m seed101.get) : m.load32 1047816 = some 1624800#32 :=
  CatByteTrace.Width.read_ok .b32 m 1047816 1624800 (by simp only [CatByteTrace.Width.bytes]; omega)
    (CatByteTrace.readLE_ok h 1047816 4 1624800 (by kernel_rfl))
private theorem read_drop_chunk (m : Mem) (fit : 1703936 ≤ m.size)
    (h : CatByteTrace.Models m seed101.get) : m.load32 1624796 = some 131#32 :=
  CatByteTrace.Width.read_ok .b32 m 1624796 131 (by simp only [CatByteTrace.Width.bytes]; omega)
    (CatByteTrace.readLE_ok h 1624796 4 131 (by kernel_rfl))
private theorem read_drop_next (m : Mem) (fit : 1703936 ≤ m.size)
    (h : CatByteTrace.Models m seed101.get) : m.load32 1624924 = some 35#32 :=
  CatByteTrace.Width.read_ok .b32 m 1624924 35 (by simp only [CatByteTrace.Width.bytes]; omega)
    (CatByteTrace.readLE_ok h 1624924 4 35 (by kernel_rfl))
private theorem read_drop_bins (m : Mem) (fit : 1703936 ≤ m.size)
    (h : CatByteTrace.Models m seed101.get) : m.load32 1624160 = some 16#32 :=
  CatByteTrace.Width.read_ok .b32 m 1624160 16 (by simp only [CatByteTrace.Width.bytes]; omega)
    (CatByteTrace.readLE_ok h 1624160 4 16 (by kernel_rfl))
theorem derive (strict : Bool) (nan : NanChoice) (stdin : List UInt8)
    (late45 : CatLocale.Room) (fit : 1703936 ≤ late45.mem.size)
    (seedOk : CatByteTrace.Models late45.mem CatLocaleTailMemory.seed.get)
    (call : Coreutils.f660 (Wasi.host Coreutils.module nan strict) 92
      ((CatLocaleMid.frames stdin late45).snap 44) (CatLocaleEarly.prior stdin)
      1047792#32 0#32 1048192#32 1047928#32 1624688#32 3#32 =
      .ok [] ⟨late45.mem,[.i32 1047792#32,.i32 0#32],CatLocaleEarly.prior stdin⟩) :
    CatLocaleMid.Tail strict nan stdin late45
      (CatLocaleDrop.result ((CatLocaleMid.frames stdin late45).snap 101)) := by
  let fr := CatLocaleMid.frames stdin late45
  have state45 : 1703936 ≤ (fr.snap 45).size ∧ CatByteTrace.Models (fr.snap 45) seed45.get := ⟨fit, seedOk⟩
  have r_load64_n36_9 := read_load64_n36_9 (fr.snap 45) state45.1 state45.2
  have state46 := state_46 fr state45.1 state45.2
  have r_load64_n36_11 := read_load64_n36_11 (fr.snap 46) state46.1 state46.2
  have state47 := state_47 fr state46.1 state46.2
  have r_load64_n36_13 := read_load64_n36_13 (fr.snap 47) state47.1 state47.2
  have state48 := state_48 fr state47.1 state47.2
  have r_load64_n36_15 := read_load64_n36_15 (fr.snap 48) state48.1 state48.2
  have state49 := state_49 fr state48.1 state48.2
  have r_load64_n36_17 := read_load64_n36_17 (fr.snap 49) state49.1 state49.2
  have state50 := state_50 fr state49.1 state49.2
  have r_load64_n36_19 := read_load64_n36_19 (fr.snap 50) state50.1 state50.2
  have state51 := state_51 fr state50.1 state50.2
  have r_load32_n36_21 := read_load32_n36_21 (fr.snap 51) state51.1 state51.2
  have r_load32_n37_0 := read_load32_n37_0 (fr.snap 51) state51.1 state51.2
  have state52 := state_52 fr state51.1 state51.2
  have r_load64_n37_2 := read_load64_n37_2 (fr.snap 52) state52.1 state52.2
  have state53 := state_53 fr state52.1 state52.2
  have r_load64_n37_4 := read_load64_n37_4 (fr.snap 53) state53.1 state53.2
  have state54 := state_54 fr state53.1 state53.2
  have r_load64_n37_6 := read_load64_n37_6 (fr.snap 54) state54.1 state54.2
  have state55 := state_55 fr state54.1 state54.2
  have r_load64_n37_8 := read_load64_n37_8 (fr.snap 55) state55.1 state55.2
  have state56 := state_56 fr state55.1 state55.2
  have r_load64_n37_10 := read_load64_n37_10 (fr.snap 56) state56.1 state56.2
  have state57 := state_57 fr state56.1 state56.2
  have state58 := state_58 fr state57.1 state57.2
  have state59 := state_59 fr state58.1 state58.2
  have state60 := state_60 fr state59.1 state59.2
  have state61 := state_61 fr state60.1 state60.2
  have state62 := state_62 fr state61.1 state61.2
  have state63 := state_63 fr state62.1 state62.2
  have r_load8_lang_1047856 := read_load8_lang_1047856 (fr.snap 63) state63.1 state63.2
  have r_load8_lang_1047857 := read_load8_lang_1047857 (fr.snap 63) state63.1 state63.2
  have r_load8_lang_1047858 := read_load8_lang_1047858 (fr.snap 63) state63.1 state63.2
  have r_load8_lang_1047859 := read_load8_lang_1047859 (fr.snap 63) state63.1 state63.2
  have r_load8_lang_1047860 := read_load8_lang_1047860 (fr.snap 63) state63.1 state63.2
  have r_load8_lang_1047861 := read_load8_lang_1047861 (fr.snap 63) state63.1 state63.2
  have r_load8_lang_1047862 := read_load8_lang_1047862 (fr.snap 63) state63.1 state63.2
  have r_load8_lang_1047863 := read_load8_lang_1047863 (fr.snap 63) state63.1 state63.2
  have r_load8_lang_1047864 := read_load8_lang_1047864 (fr.snap 63) state63.1 state63.2
  have r_load8_lang_1047868 := read_load8_lang_1047868 (fr.snap 63) state63.1 state63.2
  have r_load8_lang_1047869 := read_load8_lang_1047869 (fr.snap 63) state63.1 state63.2
  have r_load8_lang_1047870 := read_load8_lang_1047870 (fr.snap 63) state63.1 state63.2
  have r_load8_lang_1047871 := read_load8_lang_1047871 (fr.snap 63) state63.1 state63.2
  have r_load32_lang_1047872 := read_load32_lang_1047872 (fr.snap 63) state63.1 state63.2
  have r_load8_lang_1047928 := read_load8_lang_1047928 (fr.snap 63) state63.1 state63.2
  have r_load8_lang_1047929 := read_load8_lang_1047929 (fr.snap 63) state63.1 state63.2
  have r_load8_lang_1047930 := read_load8_lang_1047930 (fr.snap 63) state63.1 state63.2
  have r_load8_lang_1047931 := read_load8_lang_1047931 (fr.snap 63) state63.1 state63.2
  have r_load8_lang_1047932 := read_load8_lang_1047932 (fr.snap 63) state63.1 state63.2
  have r_load8_lang_1047933 := read_load8_lang_1047933 (fr.snap 63) state63.1 state63.2
  have r_load8_lang_1047934 := read_load8_lang_1047934 (fr.snap 63) state63.1 state63.2
  have r_load8_lang_1047935 := read_load8_lang_1047935 (fr.snap 63) state63.1 state63.2
  have r_load8_lang_1047936 := read_load8_lang_1047936 (fr.snap 63) state63.1 state63.2
  have r_load8_lang_1047940 := read_load8_lang_1047940 (fr.snap 63) state63.1 state63.2
  have r_load8_lang_1047941 := read_load8_lang_1047941 (fr.snap 63) state63.1 state63.2
  have r_load8_lang_1047942 := read_load8_lang_1047942 (fr.snap 63) state63.1 state63.2
  have r_load8_lang_1047943 := read_load8_lang_1047943 (fr.snap 63) state63.1 state63.2
  have r_load32_lang_1047944 := read_load32_lang_1047944 (fr.snap 63) state63.1 state63.2
  have state64 := state_64 fr state63.1 state63.2
  have state65 := state_65 fr state64.1 state64.2
  have state66 := state_66 fr state65.1 state65.2
  have state67 := state_67 fr state66.1 state66.2
  have state68 := state_68 fr state67.1 state67.2
  have state69 := state_69 fr state68.1 state68.2
  have state70 := state_70 fr state69.1 state69.2
  have state71 := state_71 fr state70.1 state70.2
  have state72 := state_72 fr state71.1 state71.2
  have state73 := state_73 fr state72.1 state72.2
  have state74 := state_74 fr state73.1 state73.2
  have state75 := state_75 fr state74.1 state74.2
  have state76 := state_76 fr state75.1 state75.2
  have r_load32_n41_0 := read_load32_n41_0 (fr.snap 76) state76.1 state76.2
  have state77 := state_77 fr state76.1 state76.2
  have r_load32_n41_2 := read_load32_n41_2 (fr.snap 77) state77.1 state77.2
  have state78 := state_78 fr state77.1 state77.2
  have state79 := state_79 fr state78.1 state78.2
  have state80 := state_80 fr state79.1 state79.2
  have state81 := state_81 fr state80.1 state80.2
  have state82 := state_82 fr state81.1 state81.2
  have state83 := state_83 fr state82.1 state82.2
  have state84 := state_84 fr state83.1 state83.2
  have state85 := state_85 fr state84.1 state84.2
  have state86 := state_86 fr state85.1 state85.2
  have state87 := state_87 fr state86.1 state86.2
  have state88 := state_88 fr state87.1 state87.2
  have state89 := state_89 fr state88.1 state88.2
  have state90 := state_90 fr state89.1 state89.2
  have state91 := state_91 fr state90.1 state90.2
  have state92 := state_92 fr state91.1 state91.2
  have state93 := state_93 fr state92.1 state92.2
  have r_load32_n43_29 := read_load32_n43_29 (fr.snap 93) state93.1 state93.2
  have r_load32_n46_0 := read_load32_n46_0 (fr.snap 93) state93.1 state93.2
  have r_load32_n49_0 := read_load32_n49_0 (fr.snap 93) state93.1 state93.2
  have r_load32_n49_1 := read_load32_n49_1 (fr.snap 93) state93.1 state93.2
  have state94 := state_94 fr state93.1 state93.2
  have r_loadVictimSize := read_loadVictimSize (fr.snap 94) state94.1 state94.2
  have r_loadVictim := read_loadVictim (fr.snap 94) state94.1 state94.2
  have r_loadNext := read_loadNext (fr.snap 94) state94.1 state94.2
  have r_alloc_top := read_alloc_top (fr.snap 94) state94.1 state94.2
  have r_alloc_bitmap := read_alloc_bitmap (fr.snap 94) state94.1 state94.2
  have r_alloc_head := read_alloc_head (fr.snap 94) state94.1 state94.2
  have r_alloc_link := read_alloc_link (fr.snap 94) state94.1 state94.2
  have r_alloc_next := read_alloc_next (fr.snap 94) state94.1 state94.2
  have state95 := state_95 fr state94.1 state94.2
  have state96 := state_96 fr state95.1 state95.2
  have r_load32_n52_0 := read_load32_n52_0 (fr.snap 96) state96.1 state96.2
  have state97 := state_97 fr state96.1 state96.2
  have state98 := state_98 fr state97.1 state97.2
  have state99 := state_99 fr state98.1 state98.2
  have state100 := state_100 fr state99.1 state99.2
  have state101 := state_101 fr state100.1 state100.2
  have r_load32_n56_5 := read_load32_n56_5 (fr.snap 101) state101.1 state101.2
  have r_drop_tag := read_drop_tag (fr.snap 101) state101.1 state101.2
  have r_drop_cap := read_drop_cap (fr.snap 101) state101.1 state101.2
  have r_drop_ptr := read_drop_ptr (fr.snap 101) state101.1 state101.2
  have r_drop_chunk := read_drop_chunk (fr.snap 101) state101.1 state101.2
  have r_drop_next := read_drop_next (fr.snap 101) state101.1 state101.2
  have r_drop_bins := read_drop_bins (fr.snap 101) state101.1 state101.2
  refine {
    f660_n36_8 := call
    load64_n36_9 := r_load64_n36_9
    load64_n36_11 := r_load64_n36_11
    load64_n36_13 := r_load64_n36_13
    load64_n36_15 := r_load64_n36_15
    load64_n36_17 := r_load64_n36_17
    load64_n36_19 := r_load64_n36_19
    load32_n36_21 := r_load32_n36_21
    load32_n37_0 := r_load32_n37_0
    load64_n37_2 := r_load64_n37_2
    load64_n37_4 := r_load64_n37_4
    load64_n37_6 := r_load64_n37_6
    load64_n37_8 := r_load64_n37_8
    load64_n37_10 := r_load64_n37_10
    load8_lang_1047856 := r_load8_lang_1047856
    load8_lang_1047857 := r_load8_lang_1047857
    load8_lang_1047858 := r_load8_lang_1047858
    load8_lang_1047859 := r_load8_lang_1047859
    load8_lang_1047860 := r_load8_lang_1047860
    load8_lang_1047861 := r_load8_lang_1047861
    load8_lang_1047862 := r_load8_lang_1047862
    load8_lang_1047863 := r_load8_lang_1047863
    load8_lang_1047864 := r_load8_lang_1047864
    load8_lang_1047868 := r_load8_lang_1047868
    load8_lang_1047869 := r_load8_lang_1047869
    load8_lang_1047870 := r_load8_lang_1047870
    load8_lang_1047871 := r_load8_lang_1047871
    load32_lang_1047872 := r_load32_lang_1047872
    load8_lang_1047928 := r_load8_lang_1047928
    load8_lang_1047929 := r_load8_lang_1047929
    load8_lang_1047930 := r_load8_lang_1047930
    load8_lang_1047931 := r_load8_lang_1047931
    load8_lang_1047932 := r_load8_lang_1047932
    load8_lang_1047933 := r_load8_lang_1047933
    load8_lang_1047934 := r_load8_lang_1047934
    load8_lang_1047935 := r_load8_lang_1047935
    load8_lang_1047936 := r_load8_lang_1047936
    load8_lang_1047940 := r_load8_lang_1047940
    load8_lang_1047941 := r_load8_lang_1047941
    load8_lang_1047942 := r_load8_lang_1047942
    load8_lang_1047943 := r_load8_lang_1047943
    load32_lang_1047944 := r_load32_lang_1047944
    load32_n41_0 := r_load32_n41_0
    load32_n41_2 := r_load32_n41_2
    load32_n43_29 := r_load32_n43_29
    load32_n46_0 := r_load32_n46_0
    load32_n49_0 := r_load32_n49_0
    load32_n49_1 := r_load32_n49_1
    loadVictimSize := r_loadVictimSize
    loadVictim := r_loadVictim
    loadNext := r_loadNext
    load32_n52_0 := r_load32_n52_0
    load32_n56_5 := r_load32_n56_5
    layout94 := ⟨r_alloc_top, r_alloc_bitmap, r_alloc_head, r_alloc_link, r_alloc_next⟩
    layout101 := ⟨r_drop_tag, r_drop_cap, r_drop_ptr, r_drop_chunk, r_drop_next, r_drop_bins⟩
    post := rfl
  }
#print axioms derive
end CatLocaleTailCompose
