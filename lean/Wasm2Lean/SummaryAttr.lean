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
end Wasm2Lean.SummaryImpl
