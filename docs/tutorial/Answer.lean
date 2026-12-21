import Example

open Wasm2Lean

/-- The only export returns 42 and preserves the memory and host world. -/
theorem Answer.returns42 {σ : Type} (host : Host σ) (fuel : Nat) (mem : Mem) (w : World σ) :
    Example.f0 host (fuel + 1) mem w = .ok [.i32 42#32] ⟨mem, [], w⟩ := by
  rw [Example.f0.eq_succ, Example.f0.n0.eq]
