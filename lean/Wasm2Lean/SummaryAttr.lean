/-
  Wasm2Lean.SummaryAttr — the simp set used to simplify lifted summaries
  (declared here because an attribute cannot be used in the file that registers it).
-/
import Lean
/-- rewriting rules for simplified ("stack-free") summaries; see `Wasm2Lean.Summary` -/
register_simp_attr w2l_sf
/-- rules that push the view of an outcome above an address inward; see `Wasm2Lean.Summary` -/
register_simp_attr w2l_view
/-- rules that push the continuation of a call into the callee's summary; see `Wasm2Lean.Summary` -/
register_simp_attr w2l_call

namespace Wasm2Lean.SummaryImpl
/-- separation side conditions `e + w ≤ lo ∨ hi ≤ e` that the discharger could not prove in the
    current `w2l_summary` attempt, as (e, w): candidates for hypotheses of the next attempt -/
initialize sepLog : IO.Ref (Array (Lean.Expr × Nat)) ← IO.mkRef #[]

/-- what a tactic wants `w2l_summary` to say about the attempt that produced the theorem (a
    tactic that fails and falls back cannot log: its messages are rolled back with its state) -/
initialize noteLog : IO.Ref (Array String) ← IO.mkRef #[]
end Wasm2Lean.SummaryImpl

/-- rules that push an observation of an outcome (`FRes.obs`, `FRes.isTrap`, `FRes.isOof`)
    inward, to the leaves of a summary; see `Wasm2Lean.Props` -/
register_simp_attr w2l_obs
/-- the integer primitives of the semantics as bit-vector operations, for `bv_decide`;
    see `Wasm2Lean.Props` -/
register_simp_attr w2l_bv
