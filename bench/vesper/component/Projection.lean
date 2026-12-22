import Route
import Wasm2Lean.Cert

/-! The export projection of any successful full decode is forced by the
    headers up to section 7, together with its payload. We can prove this
    independently of the cost of decoding all subsequent function bodies. -/
namespace VesperRoute
open Wasm2Lean Wasm2Lean.Decode

private theorem unchanged {id : Nat} {body : List Nat} {s t : Raw}
    (rank : 7 < sectionRank id) (step : sectionBody id body s = some t) :
    t.exports = s.exports := by
  have lo : 7 < id := by unfold sectionRank at rank; split at rank <;> omega
  have small : id = 8 ∨ id = 9 ∨ id = 10 ∨ id = 11 ∨ id = 12 ∨ 12 < id := by omega
  rcases small with rfl | rfl | rfl | rfl | rfl | big
  all_goals
    first
    | simp [sectionBody] at step
      obtain ⟨_, _, rfl⟩ := step
      rfl
    | have large : ∀ n ≤ 12, id ≠ n := by intros; omega
      simp only [sectionBody, ite_eq_right (large 0 (by decide)), ite_eq_right (large 1 (by decide)),
        ite_eq_right (large 2 (by decide)), ite_eq_right (large 3 (by decide)), ite_eq_right (large 4 (by decide)),
        ite_eq_right (large 5 (by decide)), ite_eq_right (large 6 (by decide)), ite_eq_right (large 7 (by decide)),
        ite_eq_right (large 8 (by decide)), ite_eq_right (large 9 (by decide)), ite_eq_right (large 10 (by decide)),
        ite_eq_right (large 11 (by decide)), ite_eq_right (large 12 (by decide))] at step
      contradiction

private theorem past {n prev : Nat} {bytes : List Nat} {s t : Raw}
    (rank : 7 ≤ prev) (h : sections n prev bytes s = some t) :
    t.exports = s.exports := by
  induction n generalizing prev bytes s with
  | zero => simp [sections] at h
  | succ n ih =>
    cases bytes with
    | nil => simp [sections] at h; subst t; rfl
    | cons id rest =>
      rw [sections] at h
      split at h
      · contradiction
      · split at h
        · split at h
          · exact ih rank h
          · contradiction
        · split at h
          · rename_i higher
            split at h
            · contradiction
            · split at h
              · rename_i step
                exact (ih (Nat.le_trans rank (Nat.le_of_lt higher)) h).trans
                  (unchanged (Nat.lt_of_le_of_lt rank higher) step)
              · contradiction
          · contradiction

/-- Read just a single header. A successful decoding must recurse at the
    declared boundary whether or not we have a certificate for the body. -/
private theorem advance_of_success {F : File} {f prev id a m b : Nat} {s t : Raw}
    (hh : Reads F secHdr a m (id, b-m)) (nonzero : id ≠ 0)
    (mb : m ≤ b) (bl : b ≤ F.len)
    (h : sections (f+1) prev (F.sl a F.len []) s = some t) :
    ∃ s', sectionBody id (F.sl m b []) s = some s' ∧
      sections f (sectionRank id) (F.sl b F.len []) s' = some t := by
  rw [File.sl_split F a m F.len [] hh.1 (Nat.le_trans mb bl),
      File.sl_split F m b F.len [] mb bl] at h
  have hs := hh.2.2 (F.sl m b (F.sl b F.len []))
  cases hl : F.sl a m (F.sl m b (F.sl b F.len [])) with
  | nil => rw [hl] at hs; simp [secHdr] at hs
  | cons i bs =>
    rw [hl] at hs h
    simp only [secHdr] at hs
    cases hu : u32 bs with
    | none => simp [hu] at hs
    | some p =>
      obtain ⟨size, r⟩ := p
      simp only [hu, Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hs
      have htake := takeN_sl F m b (F.sl b F.len []) mb bl
      simp [sections, hu, nonzero, htake] at h
      split at h
      · exact ⟨_, by assumption, h.2⟩
      · cases h.2

abbrev Names (xs : List Export) : Prop :=
  xs[8]? = some ⟨"vesper:certificate/kernel@0.1.0#check".toUTF8.data.toList.map UInt8.toNat, 0, 1920⟩

def Projects (F : File) (a : Nat) : Prop :=
  ∀ {n prev : Nat} {s t : Raw}, sections n prev (F.sl a F.len []) s = some t → Names t.exports

theorem skip {F : File} {id a m b : Nat} (hh : Reads F secHdr a m (id, b-m))
    (nz : id ≠ 0) (mb : m ≤ b) (bl : b ≤ F.len) (next : Projects F b) : Projects F a := by
  intro n prev s t h
  cases n with
  | zero => simp [sections] at h
  | succ n =>
    obtain ⟨_, _, tail⟩ := advance_of_success hh nz mb bl h
    exact next tail

theorem here {F : File} {a m b : Nat} (hh : Reads F secHdr a m (7, b-m))
    (mb : m ≤ b) (bl : b ≤ F.len)
    (check : (whole (vec «export») (F.slx m b [])).any (fun xs => decide (Names xs)) = true) :
    Projects F a := by
  intro n prev s t h
  cases n with
  | zero => simp [sections] at h
  | succ n =>
    obtain ⟨s', body, tail⟩ := advance_of_success hh (by decide) mb bl h
    rw [File.slx_eq F m b [] mb bl] at check
    rw [past (by decide) tail]
    simp [sectionBody] at body
    obtain ⟨xs, eq, rfl⟩ := body
    simpa [eq] using check

theorem projected {F : File} {mod : Module} (big : 8 ≤ F.len)
    (hdr : F.slx 0 8 [] = [0,97,115,109,1,0,0,0])
    (chain : Projects F 8) (ok : decode F.bytes = some mod) : Names mod.exports := by
  have hb : F.bytes = 0 :: 97 :: 115 :: 109 :: 1 :: 0 :: 0 :: 0 :: F.sl 8 F.len [] := by
    rw [File.bytes_eq_sl, File.sl_split F 0 8 F.len [] (Nat.zero_le 8) big, File.sl_app,
      ← File.slx_eq F 0 8 [] (Nat.zero_le 8) big, hdr]
    rfl
  rw [hb, decode] at ok
  split at ok
  · contradiction
  · rename_i sec
    split at ok
    · contradiction
    · split at ok
      · cases ok; exact chain sec
      · contradiction
end VesperRoute
