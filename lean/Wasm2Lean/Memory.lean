/-
  Wasm2Lean.Memory — one little-endian linear memory.
  Bounds failures are `none`; the semantics turns them into traps.
-/
import Wasm2Lean.Basic
namespace Wasm2Lean

structure Mem where
  bytes : ByteArray
  /-- hard page limit: the declared maximum, or 65536 -/
  maxPages : Nat

namespace Mem

def pageSize : Nat := 65536
def size (m : Mem) : Nat := m.bytes.size
def pages (m : Mem) : Nat := m.bytes.size / pageSize

def readLE (b : ByteArray) (ea : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => (b.get! ea).toNat + 256 * readLE b (ea+1) n

def writeLE (b : ByteArray) (ea : Nat) : Nat → Nat → ByteArray
  | 0, _ => b
  | n+1, v => writeLE (b.set! ea (UInt8.ofNat (v % 256))) (ea+1) n (v / 256)

def fillBytes (b : ByteArray) (ea : Nat) (v : UInt8) : Nat → ByteArray
  | 0 => b
  | n+1 => fillBytes (b.set! ea v) (ea+1) v n

def load8Impl (m : Mem) (ea : Nat) : Option (BitVec 8) :=
  if ea + 1 ≤ m.size then some (BitVec.ofNat 8 (readLE m.bytes ea 1)) else none
def load16Impl (m : Mem) (ea : Nat) : Option (BitVec 16) :=
  if ea + 2 ≤ m.size then some (BitVec.ofNat 16 (readLE m.bytes ea 2)) else none
def load32Impl (m : Mem) (ea : Nat) : Option (BitVec 32) :=
  if ea + 4 ≤ m.size then some (BitVec.ofNat 32 (readLE m.bytes ea 4)) else none
def load64Impl (m : Mem) (ea : Nat) : Option (BitVec 64) :=
  if ea + 8 ≤ m.size then some (BitVec.ofNat 64 (readLE m.bytes ea 8)) else none

def load128Impl (m : Mem) (ea : Nat) : Option (BitVec 128) :=
  if ea + 16 ≤ m.size then some (BitVec.ofNat 128 (readLE m.bytes ea 16)) else none

def store8Impl (m : Mem) (ea : Nat) (v : BitVec 8) : Option Mem :=
  if ea + 1 ≤ m.size then some ⟨writeLE m.bytes ea 1 v.toNat, m.maxPages⟩ else none
def store16Impl (m : Mem) (ea : Nat) (v : BitVec 16) : Option Mem :=
  if ea + 2 ≤ m.size then some ⟨writeLE m.bytes ea 2 v.toNat, m.maxPages⟩ else none
def store32Impl (m : Mem) (ea : Nat) (v : BitVec 32) : Option Mem :=
  if ea + 4 ≤ m.size then some ⟨writeLE m.bytes ea 4 v.toNat, m.maxPages⟩ else none
def store64Impl (m : Mem) (ea : Nat) (v : BitVec 64) : Option Mem :=
  if ea + 8 ≤ m.size then some ⟨writeLE m.bytes ea 8 v.toNat, m.maxPages⟩ else none

def store128Impl (m : Mem) (ea : Nat) (v : BitVec 128) : Option Mem :=
  if ea + 16 ≤ m.size then some ⟨writeLE m.bytes ea 16 v.toNat, m.maxPages⟩ else none

/-- `memory.grow`: `none` when the page limit would be exceeded. -/
def growImpl (m : Mem) (n : Nat) : Option Mem :=
  if m.pages + n ≤ m.maxPages then
    some ⟨m.bytes ++ ByteArray.mk (Array.replicate (n * pageSize) 0), m.maxPages⟩
  else none

/-- `memory.copy` (memmove semantics). -/
def copyImpl (m : Mem) (d s n : Nat) : Option Mem :=
  if s + n ≤ m.size ∧ d + n ≤ m.size then
    some ⟨m.bytes.copySlice s m.bytes d n, m.maxPages⟩
  else none

/-- `memory.fill`. -/
def fillImpl (m : Mem) (d : Nat) (v : BitVec 32) (n : Nat) : Option Mem :=
  if d + n ≤ m.size then some ⟨fillBytes m.bytes d (UInt8.ofNat (v.toNat % 256)) n, m.maxPages⟩ else none

/-! Sealed entry points (see `sealv`): these are what the semantics and the lifted
    summaries use; `*_eq` exposes the implementation for proofs. -/
def load8 (m : Mem) (ea : Nat) : Option (BitVec 8) := sealv (load8Impl m ea)
def load16 (m : Mem) (ea : Nat) : Option (BitVec 16) := sealv (load16Impl m ea)
def load32 (m : Mem) (ea : Nat) : Option (BitVec 32) := sealv (load32Impl m ea)
def load64 (m : Mem) (ea : Nat) : Option (BitVec 64) := sealv (load64Impl m ea)
def load128 (m : Mem) (ea : Nat) : Option (BitVec 128) := sealv (load128Impl m ea)
def store8 (m : Mem) (ea : Nat) (v : BitVec 8) : Option Mem := sealv (store8Impl m ea v)
def store16 (m : Mem) (ea : Nat) (v : BitVec 16) : Option Mem := sealv (store16Impl m ea v)
def store32 (m : Mem) (ea : Nat) (v : BitVec 32) : Option Mem := sealv (store32Impl m ea v)
def store64 (m : Mem) (ea : Nat) (v : BitVec 64) : Option Mem := sealv (store64Impl m ea v)
def store128 (m : Mem) (ea : Nat) (v : BitVec 128) : Option Mem := sealv (store128Impl m ea v)
def grow (m : Mem) (n : Nat) : Option Mem := sealv (growImpl m n)
def copy (m : Mem) (d s n : Nat) : Option Mem := sealv (copyImpl m d s n)
def fill (m : Mem) (d : Nat) (v : BitVec 32) (n : Nat) : Option Mem := sealv (fillImpl m d v n)
theorem load8_eq (m : Mem) (ea : Nat) : load8 m ea = load8Impl m ea := sealv_eq _
theorem load16_eq (m : Mem) (ea : Nat) : load16 m ea = load16Impl m ea := sealv_eq _
theorem load32_eq (m : Mem) (ea : Nat) : load32 m ea = load32Impl m ea := sealv_eq _
theorem load64_eq (m : Mem) (ea : Nat) : load64 m ea = load64Impl m ea := sealv_eq _
theorem load128_eq (m : Mem) (ea : Nat) : load128 m ea = load128Impl m ea := sealv_eq _
theorem store8_eq (m : Mem) (ea : Nat) (v : BitVec 8) : store8 m ea v = store8Impl m ea v := sealv_eq _
theorem store16_eq (m : Mem) (ea : Nat) (v : BitVec 16) : store16 m ea v = store16Impl m ea v := sealv_eq _
theorem store32_eq (m : Mem) (ea : Nat) (v : BitVec 32) : store32 m ea v = store32Impl m ea v := sealv_eq _
theorem store64_eq (m : Mem) (ea : Nat) (v : BitVec 64) : store64 m ea v = store64Impl m ea v := sealv_eq _
theorem store128_eq (m : Mem) (ea : Nat) (v : BitVec 128) : store128 m ea v = store128Impl m ea v := sealv_eq _
theorem grow_eq (m : Mem) (n : Nat) : grow m n = growImpl m n := sealv_eq _
theorem copy_eq (m : Mem) (d s n : Nat) : copy m d s n = copyImpl m d s n := sealv_eq _
theorem fill_eq (m : Mem) (d : Nat) (v : BitVec 32) (n : Nat) : fill m d v n = fillImpl m d v n := sealv_eq _

end Mem
end Wasm2Lean
