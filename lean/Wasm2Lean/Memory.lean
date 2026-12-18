/-
  Wasm2Lean.Memory — one little-endian linear memory.
  Bounds failures are `none`; the semantics turns them into traps.
-/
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

def load8 (m : Mem) (ea : Nat) : Option (BitVec 8) :=
  if ea + 1 ≤ m.size then some (BitVec.ofNat 8 (readLE m.bytes ea 1)) else none
def load16 (m : Mem) (ea : Nat) : Option (BitVec 16) :=
  if ea + 2 ≤ m.size then some (BitVec.ofNat 16 (readLE m.bytes ea 2)) else none
def load32 (m : Mem) (ea : Nat) : Option (BitVec 32) :=
  if ea + 4 ≤ m.size then some (BitVec.ofNat 32 (readLE m.bytes ea 4)) else none
def load64 (m : Mem) (ea : Nat) : Option (BitVec 64) :=
  if ea + 8 ≤ m.size then some (BitVec.ofNat 64 (readLE m.bytes ea 8)) else none

def store8 (m : Mem) (ea : Nat) (v : BitVec 8) : Option Mem :=
  if ea + 1 ≤ m.size then some ⟨writeLE m.bytes ea 1 v.toNat, m.maxPages⟩ else none
def store16 (m : Mem) (ea : Nat) (v : BitVec 16) : Option Mem :=
  if ea + 2 ≤ m.size then some ⟨writeLE m.bytes ea 2 v.toNat, m.maxPages⟩ else none
def store32 (m : Mem) (ea : Nat) (v : BitVec 32) : Option Mem :=
  if ea + 4 ≤ m.size then some ⟨writeLE m.bytes ea 4 v.toNat, m.maxPages⟩ else none
def store64 (m : Mem) (ea : Nat) (v : BitVec 64) : Option Mem :=
  if ea + 8 ≤ m.size then some ⟨writeLE m.bytes ea 8 v.toNat, m.maxPages⟩ else none

/-- `memory.grow`: `none` when the page limit would be exceeded. -/
def grow (m : Mem) (n : Nat) : Option Mem :=
  if m.pages + n ≤ m.maxPages then
    some ⟨m.bytes ++ ByteArray.mk (Array.replicate (n * pageSize) 0), m.maxPages⟩
  else none

/-- `memory.copy` (memmove semantics). -/
def copy (m : Mem) (d s n : Nat) : Option Mem :=
  if s + n ≤ m.size ∧ d + n ≤ m.size then
    some ⟨m.bytes.copySlice s m.bytes d n, m.maxPages⟩
  else none

/-- `memory.fill`. -/
def fill (m : Mem) (d : Nat) (v : BitVec 32) (n : Nat) : Option Mem :=
  if d + n ≤ m.size then some ⟨fillBytes m.bytes d (UInt8.ofNat (v.toNat % 256)) n, m.maxPages⟩ else none

end Mem
end Wasm2Lean
