/-
  Proofs about linked programs, from the equations of their modules.

  `Showcase/LinkAffine*.lean` and `Showcase/LinkChain*.lean` are the unmodified output of
  `wasm2lean link` for two programs of the multi-module track
  (bench/tracks/multi/src/wat/func_import and chain3): every module lifted once, on its
  own, and a link certificate.  Nothing in the lifted modules knows about the other
  modules: their equations hold for every host.  Here the host of each instance is the
  rest of the program (`Link.host`), the link equations `iK.impF` say what each import
  is, and the equations of the callee take over from there.
-/
import Showcase.LinkAffine
import Showcase.LinkChain
open Wasm2Lean

namespace LinkAffine

/-- `main` calls `math.mul` inside the program: the product, nothing else changes
    (but the call is on the trace of `main`). -/
theorem call_mul {σ : Type} (ext : Nat → Host σ) (n : Nat) (a b : BitVec 32) (ps : Link.PState σ)
    (tr : List Event) :
    hostCall (Link.host insts ext (n + 2) 1) 1 [.i32 a, .i32 b] ⟨Link.emptyMem, [], ⟨ps, tr⟩⟩ =
      .ok [.i32 (a * b)] ⟨Link.emptyMem, [], ⟨ps, ⟨.imp 1, [.i32 a, .i32 b], Link.emptyMem.pages, some [.i32 (a * b)]⟩ :: tr⟩⟩ := by
  unfold hostCall
  rw [i1.imp1]
  have h : invoke (Link.host insts ext (n + 1) 0) (n + 1) LinkAffine_math.module 1 [.i32 a, .i32 b]
      (Link.enter i1 i0 Link.emptyMem [] ps) = .ok [.i32 (a * b)] ⟨Link.emptyMem, [], ⟨ps, []⟩⟩ := by
    show LinkAffine_math.f1 (Link.host insts ext (n + 1) 0) (n + 1) Link.emptyMem ⟨ps, []⟩ a b = _
    rw [LinkAffine_math.f1.eq_succ, LinkAffine_math.f1.n0.eq]
  simp only [h]
  rfl

theorem call_add {σ : Type} (ext : Nat → Host σ) (n : Nat) (a b : BitVec 32) (ps : Link.PState σ)
    (tr : List Event) :
    hostCall (Link.host insts ext (n + 2) 1) 0 [.i32 a, .i32 b] ⟨Link.emptyMem, [], ⟨ps, tr⟩⟩ =
      .ok [.i32 (a + b)] ⟨Link.emptyMem, [], ⟨ps, ⟨.imp 0, [.i32 a, .i32 b], Link.emptyMem.pages, some [.i32 (a + b)]⟩ :: tr⟩⟩ := by
  unfold hostCall
  rw [i1.imp0]
  have h : invoke (Link.host insts ext (n + 1) 0) (n + 1) LinkAffine_math.module 0 [.i32 a, .i32 b]
      (Link.enter i1 i0 Link.emptyMem [] ps) = .ok [.i32 (a + b)] ⟨Link.emptyMem, [], ⟨ps, []⟩⟩ := by
    show LinkAffine_math.f0 (Link.host insts ext (n + 1) 0) (n + 1) Link.emptyMem ⟨ps, []⟩ a b = _
    rw [LinkAffine_math.f0.eq_succ, LinkAffine_math.f0.n0.eq]
  simp only [h]
  rfl

/-- **`affine` of the linked program computes `a * x + b`.**  Function 2 of instance 1
    (`main.affine`), called from outside on any state of the program, with any outside
    world: it returns `a * x + b` and the program state is unchanged.  Three units of
    fuel suffice (one per nested call). -/
theorem affine_correct {σ : Type} (ext : Nat → Host σ) (n : Nat) (a x b : BitVec 32) (ps : Link.PState σ) :
    Link.call insts ext (n + 3) 1 2 [.i32 a, .i32 x, .i32 b] ps = .ok [.i32 (a * x + b)] ps := by
  have h : invoke (Link.host insts ext (n + 3) 1) (n + 3) LinkAffine_main.module 2 [.i32 a, .i32 x, .i32 b]
      ⟨Link.emptyMem, [], ⟨ps, []⟩⟩ =
      .ok [.i32 (a * x + b)] ⟨Link.emptyMem, [], ⟨ps,
        [⟨.imp 0, [.i32 (a * x), .i32 b], Link.emptyMem.pages, some [.i32 (a * x + b)]⟩, ⟨.imp 1, [.i32 a, .i32 x], Link.emptyMem.pages, some [.i32 (a * x)]⟩]⟩⟩ := by
    show LinkAffine_main.f2 (Link.host insts ext (n + 3) 1) (n + 3) Link.emptyMem ⟨ps, []⟩ a x b = _
    rw [LinkAffine_main.f2.eq_succ, LinkAffine_main.f2.n0.eq, call_mul]
    simp only [callRetK, decodeTuple, decodeVal, call_add]
  have hc : Link.checkout i1 ps = (Link.emptyMem, [], ps) := rfl
  have hm : i1.mod = LinkAffine_main.module := rfl
  rw [Link.call_inst insts ext (n + 3) 1 2 _ ps i1 rfl, hc, hm]
  simp only [h]
  rfl

#print axioms affine_correct

end LinkAffine

/-! ### state in another instance

  `chain3`: `base` counts the calls of `step` in a global of its own; `mid.two_steps` calls
  `step` twice; `main.run x` calls `step`, then `two_steps` on the result, then reads the
  counter through `base.calls`.  Three instances, one of them reached along two paths. -/
namespace LinkChain

/-- a state of the program in which the counter of `base` (the only global) is `c` -/
abbrev St {σ : Type} (mems : List Mem) (c : BitVec 32) (tables : List (List (Option (Nat × Nat)))) (hs : σ)
    (trace : List Link.XEvent) : Link.PState σ := { mems := mems, globals := [.i32 c], tables := tables, hs := hs, trace := trace }

section
variable {σ : Type} (ext : Nat → Host σ) (mems : List Mem) (tables : List (List (Option (Nat × Nat)))) (hs : σ)
  (trace : List Link.XEvent)

/-- `base.step` on the program state: the result and the counter -/
theorem step_at (h : Host (Link.PState σ)) (n : Nat) (v c : BitVec 32) :
    invoke h (n + 1) LinkChain_base.module 0 [.i32 v] ⟨Link.emptyMem, [.i32 c], ⟨St mems c tables hs trace, []⟩⟩ =
      .ok [.i32 (v * 3#32 + (c + 1#32))] ⟨Link.emptyMem, [.i32 (c + 1#32)], ⟨St mems c tables hs trace, []⟩⟩ := by
  show LinkChain_base.f0 h (n + 1) Link.emptyMem ⟨St mems c tables hs trace, []⟩ c v = _
  rw [LinkChain_base.f0.eq_succ, LinkChain_base.f0.n0.eq]

/-- `mid` calls `base.step` -/
theorem step_from_mid (n : Nat) (v c : BitVec 32) (tr : List Event) :
    hostCall (Link.host insts ext (n + 2) 1) 0 [.i32 v] ⟨Link.emptyMem, [], ⟨St mems c tables hs trace, tr⟩⟩ =
      .ok [.i32 (v * 3#32 + (c + 1#32))] ⟨Link.emptyMem, [],
        ⟨St mems (c + 1#32) tables hs trace, ⟨.imp 0, [.i32 v], Link.emptyMem.pages, some [.i32 (v * 3#32 + (c + 1#32))]⟩ :: tr⟩⟩ := by
  unfold hostCall
  rw [i1.imp0]
  have he : Link.enter i1 i0 Link.emptyMem [] (St mems c tables hs trace) =
      ⟨Link.emptyMem, [.i32 c], ⟨St mems c tables hs trace, []⟩⟩ := rfl
  simp only [he, step_at]
  rfl

/-- `main` calls `base.step` -/
theorem step_from_main (n : Nat) (v c : BitVec 32) (tr : List Event) :
    hostCall (Link.host insts ext (n + 2) 2) 1 [.i32 v] ⟨Link.emptyMem, [], ⟨St mems c tables hs trace, tr⟩⟩ =
      .ok [.i32 (v * 3#32 + (c + 1#32))] ⟨Link.emptyMem, [],
        ⟨St mems (c + 1#32) tables hs trace, ⟨.imp 1, [.i32 v], Link.emptyMem.pages, some [.i32 (v * 3#32 + (c + 1#32))]⟩ :: tr⟩⟩ := by
  unfold hostCall
  rw [i2.imp1]
  have he : Link.enter i2 i0 Link.emptyMem [] (St mems c tables hs trace) =
      ⟨Link.emptyMem, [.i32 c], ⟨St mems c tables hs trace, []⟩⟩ := rfl
  simp only [he, step_at]
  rfl

/-- `main` calls `base.calls` -/
theorem calls_from_main (n : Nat) (c : BitVec 32) (tr : List Event) :
    hostCall (Link.host insts ext (n + 2) 2) 2 [] ⟨Link.emptyMem, [], ⟨St mems c tables hs trace, tr⟩⟩ =
      .ok [.i32 c] ⟨Link.emptyMem, [],
        ⟨St mems c tables hs trace, ⟨.imp 2, [], Link.emptyMem.pages, some [.i32 c]⟩ :: tr⟩⟩ := by
  unfold hostCall
  rw [i2.imp2]
  have h : invoke (Link.host insts ext (n + 1) 0) (n + 1) LinkChain_base.module 1 []
      (Link.enter i2 i0 Link.emptyMem [] (St mems c tables hs trace)) =
      .ok [.i32 c] ⟨Link.emptyMem, [.i32 c], ⟨St mems c tables hs trace, []⟩⟩ := by
    show LinkChain_base.f1 (Link.host insts ext (n + 1) 0) (n + 1) Link.emptyMem ⟨St mems c tables hs trace, []⟩ c = _
    rw [LinkChain_base.f1.eq_succ, LinkChain_base.f1.n0.eq]
  simp only [h]
  rfl

/-- `main` calls `mid.two_steps`, which calls `base.step` twice: the counter moves by two -/
theorem two_from_main (n : Nat) (v c : BitVec 32) (tr : List Event) :
    hostCall (Link.host insts ext (n + 3) 2) 0 [.i32 v] ⟨Link.emptyMem, [], ⟨St mems c tables hs trace, tr⟩⟩ =
      .ok [.i32 ((v * 3#32 + (c + 1#32)) * 3#32 + (c + 1#32 + 1#32))] ⟨Link.emptyMem, [],
        ⟨St mems (c + 1#32 + 1#32) tables hs trace,
         ⟨.imp 0, [.i32 v], Link.emptyMem.pages, some [.i32 ((v * 3#32 + (c + 1#32)) * 3#32 + (c + 1#32 + 1#32))]⟩ :: tr⟩⟩ := by
  unfold hostCall
  rw [i2.imp0]
  have h : invoke (Link.host insts ext (n + 2) 1) (n + 2) LinkChain_mid.module 1 [.i32 v]
      (Link.enter i2 i1 Link.emptyMem [] (St mems c tables hs trace)) =
      .ok [.i32 ((v * 3#32 + (c + 1#32)) * 3#32 + (c + 1#32 + 1#32))]
        ⟨Link.emptyMem, [], ⟨St mems (c + 1#32 + 1#32) tables hs trace,
          [⟨.imp 0, [.i32 (v * 3#32 + (c + 1#32))], Link.emptyMem.pages, some [.i32 ((v * 3#32 + (c + 1#32)) * 3#32 + (c + 1#32 + 1#32))]⟩,
           ⟨.imp 0, [.i32 v], Link.emptyMem.pages, some [.i32 (v * 3#32 + (c + 1#32))]⟩]⟩⟩ := by
    show LinkChain_mid.f1 (Link.host insts ext (n + 2) 1) (n + 2) Link.emptyMem ⟨St mems c tables hs trace, []⟩ v = _
    rw [LinkChain_mid.f1.eq_succ, LinkChain_mid.f1.n0.eq]
    simp only [step_from_mid, callRetK, decodeTuple, decodeVal]
  simp only [h]
  rfl

/-- **`run` of the linked program.**  From a state in which the counter of `base` is `c`,
    `main.run x` returns `((3x + c+1)·3 + c+2)·3 + c+3 + 1000·(c+3)` and leaves the counter
    at `c + 3`; memories, tables and the outside world are untouched.  For every outside
    world `ext`. -/
theorem run_correct (n : Nat) (x c : BitVec 32) :
    Link.call insts ext (n + 4) 2 3 [.i32 x] (St mems c tables hs trace) =
      .ok [.i32 (((x * 3#32 + (c + 1#32)) * 3#32 + (c + 1#32 + 1#32)) * 3#32 + (c + 1#32 + 1#32 + 1#32) +
                 (c + 1#32 + 1#32 + 1#32) * 1000#32)]
          (St mems (c + 1#32 + 1#32 + 1#32) tables hs trace) := by
  have hc : Link.checkout i2 (St mems c tables hs trace) = (Link.emptyMem, [], St mems c tables hs trace) := rfl
  have hm : i2.mod = LinkChain_main.module := rfl
  rw [Link.call_inst insts ext (n + 4) 2 3 _ _ i2 rfl, hc, hm]
  have h : invoke (Link.host insts ext (n + 4) 2) (n + 4) LinkChain_main.module 3 [.i32 x]
      ⟨Link.emptyMem, [], ⟨St mems c tables hs trace, []⟩⟩ =
      LinkChain_main.f3 (Link.host insts ext (n + 4) 2) (n + 4) Link.emptyMem ⟨St mems c tables hs trace, []⟩ x := rfl
  rw [h, LinkChain_main.f3.eq_succ, LinkChain_main.f3.n0.eq]
  simp only [step_from_main, two_from_main, calls_from_main, callRetK, decodeTuple, decodeVal]
  rfl

end

#print axioms run_correct

end LinkChain
