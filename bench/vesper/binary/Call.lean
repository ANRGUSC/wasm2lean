import Wasm2Lean.Semantics
import Interval

namespace IntervalGuard
open Wasm2Lean

abbrev Word := BitVec 32

/-- The canonical ABI passes three (pointer, length) pairs. -/
structure Args where
  mp : Word
  ms : Word
  rp : Word
  rs : Word
  pp : Word
  ps : Word

def Args.values (a : Args) : List Value :=
  [.i32 a.mp, .i32 a.ms, .i32 a.rp, .i32 a.rs, .i32 a.pp, .i32 a.ps]

/-- All bytes of the supplied buffer are in the original shared memory.
    No digest or pointer identity is used in place of byte equality. -/
structure Encodes (m : Mem) (p n : Word) (data : List UInt8) : Prop where
  size : n.toNat = data.length
  range : p.toNat + n.toNat ≤ 2 ^ 32
  reads : ∀ i b, data[i]? = some b →
    m.load8 (p.toNat + i) = some b.toBitVec

structure BoundInput (m : Mem) (a : Args) (q : Bounds)
    (receipt pins : ByteArray) : Prop where
  manifest : Encodes m a.mp a.ms q.bytes
  certificate : Encodes m a.rp a.rs receipt.data.toList
  allowed : Encodes m a.pp a.ps pins.data.toList

theorem second_address {m : Mem} {p n : Word} {q : Bounds}
    (h : Encodes m p n q.bytes) :
    (p + I32.shrU n 1#32).toNat + 109 = p.toNat + (244 + q.left.length) := by
  have hn := h.size.trans q.size
  have hr := h.range
  have shift : (I32.shrU n 1#32).toNat = n.toNat / 2 := by
    change (n >>> (1 : Nat)).toNat = _
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  rw [BitVec.toNat_add, shift, Nat.mod_eq_of_lt (by omega)]
  omega

theorem digit_lt {x y : Digit}
    (h : (BitVec.setWidth 32 (ascii x).toBitVec).ult
      (BitVec.setWidth 32 (ascii y).toBitVec) = true) : x.val < y.val := by
  rw [BitVec.ult_iff_toNat_lt, BitVec.toNat_setWidth, BitVec.toNat_setWidth] at h
  change (48 + x.val) % 256 % 2 ^ 32 < (48 + y.val) % 256 % 2 ^ 32 at h
  omega

variable {σ : Type}

/-- Keep the private globals and world of the checker separate from those of
    the calling guard. Memory is shared. -/
abbrev Instance (σ : Type) := List Value × World σ

def relay : FRes σ → HRes (Instance σ)
  | .ok vs st => .ok vs st.mem [] (st.globals, st.world)
  | .trap st => .trap st.mem [] (st.globals, st.world)
  | .exit c st => .exit c st.mem [] (st.globals, st.world)
  | .oof => .oof
  | .invalid => .invalid
  | .unsupported => .unsupported

/-- One import. Its meaning is the actual Wasm2Lean invocation, including all
    nested calls, with no assumption on the returned value. -/
def link (core : Module) (host : Host σ) (fuel : Nat) : Host (Instance σ) where
  call := fun _ args mem _ s => relay (invoke host fuel core 1920 args ⟨mem, s.1, s.2⟩)
  nan := host.nan

def succeeds (r : FRes σ) : Prop := ∃ st, r = .ok [.i32 1#32] st

end IntervalGuard

namespace IntervalGuard
open Wasm2Lean

variable {σ : Type}

def afterCall (lt : Bool) (a : Args) (st : Store (Instance σ)) (r : FRes σ) :
    FRes (Instance σ) :=
  callRetK [.i32] [] (hostRes (relay r) (.imp 0) a.values st)
    (fun (ret : BitVec 32 × Unit) mem _ world =>
      .ok [.i32 (I32.ofBool lt &&& I32.ofBool (ret.1 == 1#32))] ⟨mem, [], world⟩)
    .trap .exit .oof .invalid .unsupported

theorem afterCall_iff (lt : Bool) (a : Args) (st : Store (Instance σ)) (r : FRes σ) :
    succeeds (afterCall lt a st r) ↔ lt = true ∧ succeeds r := by
  cases r with
  | ok vs t =>
    cases vs with
    | nil => simp [afterCall, succeeds, callRetK, hostRes, relay, decodeTuple]
    | cons v vs =>
      cases v <;> cases vs <;>
        simp [afterCall, succeeds, callRetK, hostRes, relay, decodeTuple, decodeVal]
      rename_i b
      cases lt <;> by_cases hb : b = 1#32 <;> simp [hb, I32.ofBool]
  | _ => simp [afterCall, succeeds, callRetK, hostRes, relay]

end IntervalGuard
