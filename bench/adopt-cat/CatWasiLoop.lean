/- Composition of exact linked POSIX and guest control-flow proofs.
   The conditions are executable memory/host premises, not opaque guest summaries. -/
import CatLoop
import CatWrappers
open Wasm2Lean
namespace CatWasiLoop
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option linter.all false

def frame (sp : BitVec 32) := sp - 16#32
def desc (sp : BitVec 32) := frame sp + 8#32
def countp (sp : BitVec 32) := frame sp + 4#32
def arguments (sp fd : BitVec 32) := CatWrappers.args fd (desc sp) 1#32 (countp sp)
def readEvent (mem : Mem) (sp : BitVec 32) : Event :=
  ⟨.imp 9, arguments sp 0#32, mem.pages, some [.i32 0#32]⟩
def writeEvent (mem : Mem) (sp : BitVec 32) : Event :=
  ⟨.imp 10, arguments sp 1#32, mem.pages, some [.i32 0#32]⟩

/-- One full read/write iteration from the actual compiled loop header.
    This specializes the input local to stdin (fd 0). `hread` and `hwrite`
    use the exact module's typed WASI host. Stack word validity, model I/O
    success, and the correspondence between count and transcript remain explicit. -/
theorem whole_write_iteration_wasi (strict : Bool) (nan : NanChoice) (fuel lf0 lf1 : Nat)
    (m r1 r2 r3 t1 t2 t3 : Mem) (s sr sw : Wasi.State) (trace : List Event)
    (sp g1 : BitVec 32) (l0 : BitVec 32) (l1 : BitVec 32) (l2 : BitVec 32) (l3 : BitVec 32) (l4 : BitVec 32) (l5 : BitVec 32) (l6 : BitVec 32) (l7 : BitVec 32) (l8 : BitVec 32) (l9 : BitVec 32) (l11 : BitVec 64) (l12 : BitVec 32) (l13 : BitVec 32) (l14 : BitVec 32) (l15 : BitVec 32) (l16 : BitVec 64) (l17 : BitVec 32) (l18 : BitVec 32) (l19 : BitVec 32) (l20 : BitVec 64) (l21 : BitVec 64) (l22 : BitVec 64) (l23 : BitVec 64) (l24 : BitVec 64) (l25 : BitVec 32) (l26 : BitVec 32) (l27 : BitVec 32) (l28 : BitVec 64) (l29 : BitVec 32) (l30 : BitVec 64) (l31 : BitVec 32) (l32 : BitVec 32) (l33 : BitVec 32) (l34 : BitVec 32) (l35 : BitVec 64) (l36 : BitVec 32) (l37 : BitVec 64)
    (n : BitVec 32) (npos : 0 < n.toNat) (max : n.toNat ≤ 65536)
    (stReadLen : m.store32 ((frame sp).toNat+12) 65536#32 = some r1)
    (stReadBuf : r1.store32 ((frame sp).toNat+8) (l1+320#32) = some r2)
    (hread : Wasi.hcall strict .fdRead (arguments sp 0#32) r2 [.i32 (frame sp), .i32 g1] s =
      .ok [.i32 0#32] r3 [.i32 (frame sp), .i32 g1] sr)
    (ldReadCount : r3.load32 ((frame sp).toNat+4) = some n)
    (stWriteLen : r3.store32 ((frame sp).toNat+12) n = some t1)
    (stWriteBuf : t1.store32 ((frame sp).toNat+8) (l1+320#32) = some t2)
    (hwrite : Wasi.hcall strict .fdWrite (arguments sp 1#32) t2 [.i32 (frame sp), .i32 g1] sr =
      .ok [.i32 0#32] t3 [.i32 (frame sp), .i32 g1] sw)
    (ldWriteCount : t3.load32 ((frame sp).toNat+4) = some n) :
    Coreutils.f17.n238 (Wasi.host Coreutils.module nan strict) ((fuel+1)+1) lf0 (lf1+1) m ⟨s, trace⟩ sp g1 l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 0#32 l11 l12 l13 l14 l15 l16 l17 l18 l19 l20 l21 l22 l23 l24 l25 l26 l27 l28 l29 l30 l31 l32 l33 l34 l35 l36 l37 =
    Coreutils.f17.n238 (Wasi.host Coreutils.module nan strict) ((fuel+1)+1) lf0 lf1 t3 ⟨sw, writeEvent t2 sp :: readEvent r2 sp :: trace⟩ sp g1 n l1 l2 l3 (l1+320#32+n) l5 0#32 l7 l8 l9 0#32 l11 l12 l13 l14 l15 l16 l17 l18 l19 l20 l21 l22 l23 l24 l25 l26 l27 l28 l29 l30 l31 l32 l33 l34 l35 l36 l37 := by
  have hr := CatPosix.read_transfer strict nan fuel m r1 r2 r3 s sr trace sp g1
    0#32 (l1+320#32) 65536#32 n stReadLen stReadBuf hread ldReadCount
  have hw := CatPosix.write_transfer strict nan fuel r3 t1 t2 t3 sr sw
    (readEvent r2 sp :: trace) sp g1 1#32 (l1+320#32) n n
    stWriteLen stWriteBuf hwrite ldWriteCount
  exact CatLoop.whole_write_iteration (Wasi.host Coreutils.module nan strict) ((fuel+1)+1) lf0 lf1
    m r3 t3 ⟨s, trace⟩ ⟨sr, readEvent r2 sp :: trace⟩
    ⟨sw, writeEvent t2 sp :: readEvent r2 sp :: trace⟩ sp g1
    l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 0#32 l11 l12 l13 l14 l15 l16 l17 l18 l19 l20 l21 l22 l23 l24 l25 l26 l27 l28 l29 l30 l31 l32 l33 l34 l35 l36 l37 n (by omega) npos max hr hw

#print axioms whole_write_iteration_wasi
end CatWasiLoop

