/-
  Showcase for workstream D (memory): the unoptimised build of `bench/src/c/structs.c`.

      struct pt { int x, y; };
      static int iabs(int v) { return v < 0 ? -v : v; }
      int manhattan(const struct pt *a, const struct pt *b) { return iabs(a->x - b->x) + iabs(a->y - b->y); }
      void scale_pt(struct pt *p, int k) { p->x *= k; p->y *= k; }

  `Showcase/StructsO0.lean` is the unmodified lifter output for the `-O0` build, and
  `Showcase/StructsO0Summaries.lean` the unmodified output of

      python3 -m wasm2lean.props stackfree bench/build/c/structs__clang-O0.wasm -n StructsO0 \
          --emit lean/Showcase/StructsO0Summaries.lean --import Showcase.StructsO0

  At `-O0` every local lives in the shadow-stack frame, and `manhattan` calls `iabs` twice.
  The summaries state what the functions do without any of that traffic.  Below they are
  used by hand: a typed view of the struct, and the frame of the function.
-/
import Showcase.StructsO0Summaries
open Wasm2Lean
set_option linter.deprecated false
namespace StructsShowcase

/-- `scale_pt(p, k)` at `-O0`, with the struct read through a typed view: it returns
    normally, both fields are multiplied by `k`, and no byte outside the struct and
    outside the dead frame `[sp - 16, sp)` changes. -/
theorem scale_pt_spec {σ : Type} (host : Host σ) (fuel : Nat) (mem : Mem) (w : World σ) (g0 g1 p k : BitVec 32)
    (hsp : 16 ≤ g0.toNat) (hmem : g0.toNat ≤ mem.size)
    (hsep : p.toNat + 8 ≤ g0.toNat - 16 ∨ g0.toNat ≤ p.toNat) (hp : p.toNat + 8 ≤ mem.size) :
    ∃ m', StructsO0.f3 host (fuel + 1) mem w g0 g1 p k = .ok [] ⟨m', [.i32 g0, .i32 g1], w⟩ ∧
      m'.u32s p.toNat 2 = (mem.u32s p.toNat 2).map (· * k) ∧
      ∀ a, (a < p.toNat ∨ p.toNat + 8 ≤ a) → (a < g0.toNat - 16 ∨ g0.toNat ≤ a) → m'.byte a = mem.byte a := by
  have h := StructsO0.f3.sx host fuel mem w g0 g1 p k hsp hmem (by omega) (by omega)
  rw [if_pos (by omega), if_pos (by omega)] at h
  refine ⟨_, h, ?_, ?_⟩
  · -- the struct as two words: the two stores are a `set` on the view
    have e0 : p.toNat = p.toNat + 4 * 0 := by omega
    have e1 : p.toNat + 4 = p.toNat + 4 * 1 := by omega
    have hx : ((mem.write32 (g0.toNat - 16 + 12) p).write32 (g0.toNat - 16 + 8) k).u32s p.toNat 2 = mem.u32s p.toNat 2 := by
      rw [Mem.u32s_write32_disjoint (by omega), Mem.u32s_write32_disjoint (by omega)]
    conv => lhs; rw [e1]
    rw [Mem.u32s_write32_at (by omega) (by simp only [Mem.size_write32]; omega)]
    conv => lhs; arg 1; arg 1; arg 2; rw [e0]
    rw [Mem.u32s_write32_at (by omega) (by simp only [Mem.size_write32]; omega), hx]
    simp [Mem.u32s, List.range_succ]
  · intro a ha hf
    rw [Mem.byte_write32_of_disjoint (by omega), Mem.byte_write32_of_disjoint (by omega),
        Mem.byte_write32_of_disjoint (by omega), Mem.byte_write32_of_disjoint (by omega)]

/-- The same function through its kernel-checked frame contract, for every host, every
    argument list and every fuel: the memory keeps its size, global 1 keeps its value, and
    the world is untouched (no call left the instance, the host state is the same).
    (The effect of function 3 is "writes memory, sets global 0": at `-O0` it moves the
    stack pointer and moves it back, and a frame contract does not track values.) -/
theorem scale_pt_frame {σ : Type} (host : Host σ) (hp : host.indirect = none) (fuel : Nat) (args : List Value)
    (st : Store σ) (vs : List Value) (st' : Store σ)
    (h : invoke host fuel StructsO0.module 3 args st = .ok vs st') :
    st'.mem.size = st.mem.size ∧ st'.globals[1]? = st.globals[1]? ∧ st'.world = st.world := by
  have hf := StructsO0.f3.frame host hp fuel args st
  rw [h] at hf
  exact ⟨Frame.Eff.R_size (by decide) (by decide) hf, Frame.Eff.R_global (by decide) hf 1 (by decide),
    Frame.Eff.R_world (by decide) hf⟩

/-- `manhattan(a, b)` at `-O0`: on every path that returns, the visible memory is the
    initial one.  (The summary lists the four paths; this only reads off their memory.) -/
example := @StructsO0.f0.stackfree

end StructsShowcase

#print axioms StructsShowcase.scale_pt_spec
#print axioms StructsShowcase.scale_pt_frame
#print axioms StructsO0.f0.stackfree
