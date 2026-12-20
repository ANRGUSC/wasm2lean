/- Exact cold-start allocator prefix for the canonical first four-byte request. -/
import Coreutils
import Wasm2Lean.MemLemmas

open Wasm2Lean
namespace CatFirstAllocation
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

def cookie : BitVec 32 := ((1048344#32 &&& 4294967280#32) ^^^ 1431655768#32)

def prepare (m : Mem) : Mem :=
  let a1 := m.write32 1624640 65536#32
  let a2 := a1.write64 1624644 18446744073709551615#64
  let a3 := a2.write32 1624636 65536#32
  let a4 := a3.write32 1624632 cookie
  let a5 := a4.write32 1624652 0#32
  let a6 := a5.write32 1624604 0#32
  let a7 := a6.write32 1624608 1624656#32
  let a8 := a7.write32 1624176 1624656#32
  let a9 := a8.write32 1624196 cookie
  let a10 := a9.write32 1624192 4294967295#32
  let a11 := a10.write32 1624612 13744#32
  let a12 := a11.write32 1624596 13744#32
  a12.write32 1624592 13744#32

theorem cold_prefix {σ : Type} (host : Host σ) (fuel : Nat) (m : Mem) (w : World σ)
    (g1 : BitVec 32) (a : m.load32 1624184 = some 0#32)
    (b : m.load32 1624632 = some 0#32) (fit : 1624656 ≤ m.size) :
    Coreutils.f814 host (fuel+1) m w 1048352#32 g1 4#32 =
    Coreutils.f814.n8 host fuel fuel (prepare m) w 1048336#32 g1
      4#32 1048336#32 0#32 4294967040#32 0#32 0#32 0#32 0#32 0#32 0#32 0#32 0#32 := by
  have s32 (m' : Mem) (p : Nat) (v : BitVec 32) (eq : m'.size = m.size) (h : p+4 ≤ 1624656) :
      m'.store32 p v = some (m'.write32 p v) :=
    Mem.store32_eq_some (by rw [eq]; omega)
  have s64 (m' : Mem) (p : Nat) (v : BitVec 64) (eq : m'.size = m.size) (h : p+8 ≤ 1624656) :
      m'.store64 p v = some (m'.write64 p v) :=
    Mem.store64_eq_some (by rw [eq]; omega)
  rw [Coreutils.f814.eq_succ, Coreutils.f814.n0.eq]
  simp (disch := first | rfl | decide | simp only [Mem.size_write32, Mem.size_write64]) only
    [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.zero_add, Nat.add_zero, Nat.reduceAdd,
    BitVec.reduceSub, BitVec.reduceAdd, a, b, I32.isZero_eq, BitVec.reduceBEq, Bool.cond_true,
    Bool.cond_false, optK, Coreutils.f814.n2.eq, I32.ofBool, s32, s64,
    show BitVec.ult 1638400#32 1624656#32 = false from by decide,
    show BitVec.ult 13744#32 89#32 = false from by decide]
  rfl

#print axioms cold_prefix
end CatFirstAllocation
