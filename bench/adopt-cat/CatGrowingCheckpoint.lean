/- Split growth-aware certificates at model-compaction boundaries. Every
   transition is checked against the original path semantics, and the
   only allowed compression is proved extensionally lossless. -/
import CatGrowingTrace
import CatSnapshotCompact

open Wasm2Lean CatGrowingTrace
open CatByteTrace (Models)
namespace CatGrowingCheckpoint
abbrev State := CatGrowingTrace.Snapshot.State

def normalize (s : State) : State := (s.1, CatSnapshotCompact.compact s.2)

/-- A compositional certificate may check raw bounded segments and
    compact between them. No assertion of memory contents is added. -/
def normalizePrefix (k : Nat) (s : State) : State := (s.1, CatSnapshotCompact.compactPrefix k s.2)

inductive Checked (maximum : Nat) : Path → State → State → Prop where
  | raw (p : Path) (s t : State)
    (ok : CatGrowingTrace.Snapshot.applyPath p maximum s = some t) : Checked maximum p s t
  | compact (p : Path) (s t : State)
    (ok : Checked maximum p s t) : Checked maximum p s (normalize t)
  | prefixCompact (k : Nat) (p : Path) (s t : State)
    (ok : Checked maximum p s t) : Checked maximum p s (normalizePrefix k t)
  | seq (p q : Path) (s u t : State)
    (hp : Checked maximum p s u) (hq : Checked maximum q u t) :
    Checked maximum (.seq p q) s t

theorem sound (maximum : Nat) (p : Path) (m : Mem) (s t : State)
    (fit : s.1 = m.size) (max : maximum = m.maxPages)
    (h : Models m s.2.get) (ok : Checked maximum p s t) :
    p.Valid m ∧ t.1 = (p.effect m).size ∧ Models (p.effect m) t.2.get := by
  induction ok generalizing m with
  | raw p s t ok => exact CatGrowingTrace.Snapshot.sound p m maximum s t fit max h ok
  | compact p s t _ ih =>
    obtain ⟨valid, size, model⟩ := ih m fit max h
    exact ⟨valid, size, CatSnapshotCompact.compact_models _ _ model⟩
  | prefixCompact k p s t _ ih =>
    obtain ⟨valid, size, model⟩ := ih m fit max h
    exact ⟨valid, size, CatSnapshotCompact.compactPrefix_models k _ _ model⟩
  | seq p q s u t _ _ ihp ihq =>
    obtain ⟨validP, sizeP, modelP⟩ := ihp m fit max h
    obtain ⟨validQ, sizeQ, modelQ⟩ := ihq (p.effect m) sizeP
      (max.trans (Path.maxPages p m).symm) modelP
    exact ⟨⟨validP, validQ⟩, sizeQ, modelQ⟩

/-- When a generator emits a normalized checkpoint as a literal rather
    than a function call, this equality is checked by the kernel. -/
theorem compactTo (maximum : Nat) (p : Path) (s t u : State)
    (h : Checked maximum p s t) (e : normalize t = u) : Checked maximum p s u := by
  rw [←e]
  exact .compact p s t h

theorem compactPrefixTo (maximum k : Nat) (p : Path) (s t u : State)
    (h : Checked maximum p s t) (e : normalizePrefix k t = u) : Checked maximum p s u := by
  rw [←e]
  exact .prefixCompact k p s t h

#print axioms compactPrefixTo
#print axioms sound
#print axioms compactTo
end CatGrowingCheckpoint
