/- Both parser inputs and nearby heap operations follow from the fixed
   startup and environment trace, rather than independent observations. -/
import CatParseMemory
import CatFormatTimeline

open Wasm2Lean Coreutils
namespace CatParseActual

set_option maxHeartbeats 1000000
set_option maxRecDepth 100000
set_option Elab.async false

abbrev base (stdin : List UInt8) := CatFormatTimeline.m11 stdin

theorem fit (stdin : List UInt8) : 1638400 ≤ (base stdin).size := by
  rw [CatFormatTimeline.size11]
  exact Nat.le_refl _

theorem image (stdin : List UInt8) : CatParse.Layout (base stdin) 1112780 := by
  obtain ⟨b0,b1,b2,b3,b4⟩ := CatFormatTimeline.enUS11 stdin
  exact ⟨fit stdin, (Mem.load8_eq_some_iff.mp b0).2, (Mem.load8_eq_some_iff.mp b1).2,
    (Mem.load8_eq_some_iff.mp b2).2, (Mem.load8_eq_some_iff.mp b3).2,
    (Mem.load8_eq_some_iff.mp b4).2⟩

theorem alloc26 (stdin : List UInt8) : CatLocaleAlloc.Layout26 (CatParseMemory.m25 (base stdin)) :=
  CatParseMemory.allocLayout (base stdin) (fit stdin)
    (CatFormatTimeline.allocation11 stdin) (CatFormatTimeline.tree11 stdin)
    (CatFormatTimeline.capacity11 stdin)

theorem freeFirst (stdin : List UInt8) : CatLocaleFree.First (CatParseMemory.m30 (base stdin)) :=
  CatParseMemory.freeFirstLayout (base stdin) (fit stdin) (CatFormatTimeline.allocation11 stdin)

theorem freeSecond (stdin : List UInt8) : CatLocaleFree.Second (CatParseMemory.m36 (base stdin)) :=
  CatParseMemory.freeSecondLayout (base stdin) (fit stdin)

theorem heap (stdin : List UInt8) : CatParse.Layout (CatParseMemory.m31 (base stdin)) 1624928 :=
  CatParseMemory.heapLayout (base stdin) (fit stdin)

theorem static (stdin : List UInt8) : CatParse.Layout (CatParseMemory.m40 (base stdin)) 1112780 :=
  CatParseMemory.staticLayout (base stdin) (image stdin)

theorem staticSource (stdin : List UInt8) :
    (CatParseMemory.m12 (base stdin)).load8 1112784 = some 83#8 ∧
    (CatParseMemory.m13 (base stdin)).load32 1112780 = some 1429040741#32 :=
  CatParseMemory.staticSource (base stdin) (image stdin)

theorem savedArgs (stdin : List UInt8) :
    (CatParseMemory.m44 (base stdin)).load32 1047800 = some 1624688#32 ∧
    (CatParseMemory.m44 (base stdin)).load32 1047804 = some 3#32 :=
  CatParseMemory.savedArgs (base stdin) (fit stdin)
    (CatFormatTimeline.args11 stdin).1 (CatFormatTimeline.args11 stdin).2

variable {σ : Type} (host : Host σ) (fuel : Nat) (w : World σ)

/-- No memory or helper-result premise remains for either parser call. -/
theorem firstCall (stdin : List UInt8) :
    f455 host (fuel+11) (CatParseMemory.m31 (base stdin)) w 1047792#32 0#32 1048192#32 1624928#32 5#32 =
    .ok [] ⟨CatParseMemory.m32 (base stdin), [.i32 1047792#32, .i32 0#32], w⟩ :=
  CatParse.callHeap host fuel _ w (heap stdin)

theorem secondCall (stdin : List UInt8) :
    f455 host (fuel+11) (CatParseMemory.m40 (base stdin)) w 1047792#32 0#32 1048192#32 1112780#32 5#32 =
    .ok [] ⟨CatParseMemory.m41 (base stdin), [.i32 1047792#32, .i32 0#32], w⟩ :=
  CatParse.callStatic host fuel _ w (static stdin)

#print axioms firstCall
#print axioms secondCall
#print axioms freeSecond
#print axioms staticSource
#print axioms savedArgs
end CatParseActual
