/-
  Wasm2Lean.SummaryAttr — the simp set used to simplify lifted summaries
  (declared here because an attribute cannot be used in the file that registers it).
-/
import Lean
/-- rewriting rules for simplified ("stack-free") summaries; see `Wasm2Lean.Summary` -/
register_simp_attr w2l_sf
/-- rules that push the view of an outcome above an address inward; see `Wasm2Lean.Summary` -/
register_simp_attr w2l_view
