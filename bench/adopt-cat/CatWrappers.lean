import Coreutils
open Wasm2Lean

namespace CatWrappers

theorem import_read : Wasi.fnOf Coreutils.module 9 = some .fdRead := by kernel_rfl
theorem import_write : Wasi.fnOf Coreutils.module 10 = some .fdWrite := by kernel_rfl

def args (fd iov count used : BitVec 32) : List Value :=
  [.i32 fd, .i32 iov, .i32 count, .i32 used]

def store (m : Mem) (g0 g1 : BitVec 32) (s : Wasi.State) (trace : List Event) : Store Wasi.State :=
  ⟨m, [.i32 g0, .i32 g1], ⟨s, trace⟩⟩

/-- On a normal fd_read response, the exact linked guest wrapper forwards all
    four operands in one event, preserves the response store, and returns
    the low 16 bits of the errno. -/
theorem read_normal (strict : Bool) (nan : NanChoice) (fuel : Nat) (m m' : Mem)
    (s s' : Wasi.State) (trace : List Event) (g0 g1 fd iov count used errno : BitVec 32)
    (hcall : Wasi.hcall strict .fdRead (args fd iov count used) m [.i32 g0, .i32 g1] s =
      .ok [.i32 errno] m' [.i32 g0, .i32 g1] s') :
    Coreutils.f777 (Wasi.host Coreutils.module nan strict) (fuel+1) m ⟨s, trace⟩ g0 g1 fd iov count used =
    .ok [.i32 (errno &&& 65535#32)]
      (store m' g0 g1 s' (⟨.imp 9, args fd iov count used, m.pages, some [.i32 errno]⟩ :: trace)) := by
  rw [Coreutils.f777.eq_succ, Coreutils.f777.n0.eq]
  simp only [args] at hcall
  simp only [hostCall, Wasi.host, import_read, hcall]
  rfl

/-- The linked fd_write wrapper has the same exact forwarding guarantee. -/
theorem write_normal (strict : Bool) (nan : NanChoice) (fuel : Nat) (m m' : Mem)
    (s s' : Wasi.State) (trace : List Event) (g0 g1 fd iov count used errno : BitVec 32)
    (hcall : Wasi.hcall strict .fdWrite (args fd iov count used) m [.i32 g0, .i32 g1] s =
      .ok [.i32 errno] m' [.i32 g0, .i32 g1] s') :
    Coreutils.f778 (Wasi.host Coreutils.module nan strict) (fuel+1) m ⟨s, trace⟩ g0 g1 fd iov count used =
    .ok [.i32 (errno &&& 65535#32)]
      (store m' g0 g1 s' (⟨.imp 10, args fd iov count used, m.pages, some [.i32 errno]⟩ :: trace)) := by
  rw [Coreutils.f778.eq_succ, Coreutils.f778.n0.eq]
  simp only [args] at hcall
  simp only [hostCall, Wasi.host, import_write, hcall]
  rfl

theorem read_trap (strict : Bool) (nan : NanChoice) (fuel : Nat) (m m' : Mem)
    (s s' : Wasi.State) (trace : List Event) (g0 g1 fd iov count used : BitVec 32)
    (gs : List Value)
    (hcall : Wasi.hcall strict .fdRead (args fd iov count used) m [.i32 g0, .i32 g1] s =
      .trap m' gs s') :
    Coreutils.f777 (Wasi.host Coreutils.module nan strict) (fuel+1) m ⟨s, trace⟩ g0 g1 fd iov count used =
    .trap (store m g0 g1 s (⟨.imp 9, args fd iov count used, m.pages, none⟩ :: trace)) := by
  have contract := Wasi.hcall_contract strict .fdRead (args fd iov count used) m [.i32 g0, .i32 g1] s
  rw [hcall] at contract
  obtain ⟨_, hm, hg, hs⟩ := contract
  subst m' gs s'
  rw [Coreutils.f777.eq_succ, Coreutils.f777.n0.eq]
  simp only [args] at hcall
  simp only [hostCall, Wasi.host, import_read, hcall]
  rfl

theorem write_trap (strict : Bool) (nan : NanChoice) (fuel : Nat) (m m' : Mem)
    (s s' : Wasi.State) (trace : List Event) (g0 g1 fd iov count used : BitVec 32)
    (gs : List Value)
    (hcall : Wasi.hcall strict .fdWrite (args fd iov count used) m [.i32 g0, .i32 g1] s =
      .trap m' gs s') :
    Coreutils.f778 (Wasi.host Coreutils.module nan strict) (fuel+1) m ⟨s, trace⟩ g0 g1 fd iov count used =
    .trap (store m g0 g1 s (⟨.imp 10, args fd iov count used, m.pages, none⟩ :: trace)) := by
  have contract := Wasi.hcall_contract strict .fdWrite (args fd iov count used) m [.i32 g0, .i32 g1] s
  rw [hcall] at contract
  obtain ⟨_, hm, hg, hs⟩ := contract
  subst m' gs s'
  rw [Coreutils.f778.eq_succ, Coreutils.f778.n0.eq]
  simp only [args] at hcall
  simp only [hostCall, Wasi.host, import_write, hcall]
  rfl

private def traceLength : FRes Wasi.State → Nat
  | .ok _ s => s.world.trace.length
  | .trap s => s.world.trace.length
  | .exit _ s => s.world.trace.length
  | _ => 0

/-- The stronger claim that successful guest reads leave the trace unchanged
    is false. A checked forwarding result cannot be reused for that claim. -/
theorem read_cannot_preserve_trace (strict : Bool) (nan : NanChoice) (fuel : Nat)
    (m m' : Mem) (s s' : Wasi.State) (trace : List Event)
    (g0 g1 fd iov count used errno : BitVec 32)
    (hcall : Wasi.hcall strict .fdRead (args fd iov count used) m [.i32 g0, .i32 g1] s =
      .ok [.i32 errno] m' [.i32 g0, .i32 g1] s') :
    Coreutils.f777 (Wasi.host Coreutils.module nan strict) (fuel+1) m ⟨s, trace⟩ g0 g1 fd iov count used ≠
    .ok [.i32 (errno &&& 65535#32)] (store m' g0 g1 s' trace) := by
  intro wrong
  have correct := read_normal strict nan fuel m m' s s' trace g0 g1 fd iov count used errno hcall
  have counts := congrArg traceLength (correct.symm.trans wrong)
  simp [traceLength, store] at counts

#print axioms import_read
#print axioms import_write
#print axioms read_normal
#print axioms write_normal
#print axioms read_trap
#print axioms write_trap
#print axioms read_cannot_preserve_trace
end CatWrappers
open Wasm2Lean
namespace CatPosix
set_option maxRecDepth 4096
set_option maxHeartbeats 500000

/-- On successful modeled I/O, the compiled read shim builds one
    iovec, forwards the request, returns the byte count and restores the stack. -/
theorem read_transfer (strict : Bool) (nan : NanChoice) (fuel : Nat)
    (m m1 m2 m3 : Mem) (s s' : Wasi.State) (trace : List Event)
    (sp g1 fd buf size transferred : BitVec 32)
    (hsize : m.store32 ((sp - 16#32).toNat + 12) size = some m1)
    (hptr : m1.store32 ((sp - 16#32).toNat + 8) buf = some m2)
    (hcall : Wasi.hcall strict .fdRead
      (CatWrappers.args fd ((sp - 16#32) + 8#32) 1#32 ((sp - 16#32) + 4#32))
      m2 [.i32 (sp - 16#32), .i32 g1] s =
      .ok [.i32 0#32] m3 [.i32 (sp - 16#32), .i32 g1] s')
    (hout : m3.load32 ((sp - 16#32).toNat + 4) = some transferred) :
    Coreutils.f767 (Wasi.host Coreutils.module nan strict) ((fuel+1)+1) m ⟨s, trace⟩ sp g1 fd buf size =
    .ok [.i32 transferred]
      (CatWrappers.store m3 sp g1 s'
        (⟨.imp 9, CatWrappers.args fd ((sp - 16#32) + 8#32) 1#32 ((sp - 16#32) + 4#32),
          m2.pages, some [.i32 0#32]⟩ :: trace)) := by
  rw [Coreutils.f767.eq_succ, Coreutils.f767.n0.eq]
  have call := CatWrappers.read_normal strict nan fuel m2 m3 s s' trace (sp - 16#32) g1
    fd ((sp - 16#32) + 8#32) 1#32 ((sp - 16#32) + 4#32) 0#32 hcall
  simp only [hsize, hptr, optK, call, callRetK, CatWrappers.store, decodeTuple, decodeVal]
  simp only [BitVec.zero_and, beq_self_eq_true, I32.isZero_ofBool, Bool.not_true,
    Bool.cond_false, Coreutils.f767.n1.eq, hout, optK, Coreutils.f767.n2.eq, BitVec.sub_add_cancel]

/-- On successful modeled I/O, the compiled write shim builds one
    iovec, forwards the request, returns the byte count and restores the stack. -/
theorem write_transfer (strict : Bool) (nan : NanChoice) (fuel : Nat)
    (m m1 m2 m3 : Mem) (s s' : Wasi.State) (trace : List Event)
    (sp g1 fd buf size transferred : BitVec 32)
    (hsize : m.store32 ((sp - 16#32).toNat + 12) size = some m1)
    (hptr : m1.store32 ((sp - 16#32).toNat + 8) buf = some m2)
    (hcall : Wasi.hcall strict .fdWrite
      (CatWrappers.args fd ((sp - 16#32) + 8#32) 1#32 ((sp - 16#32) + 4#32))
      m2 [.i32 (sp - 16#32), .i32 g1] s =
      .ok [.i32 0#32] m3 [.i32 (sp - 16#32), .i32 g1] s')
    (hout : m3.load32 ((sp - 16#32).toNat + 4) = some transferred) :
    Coreutils.f768 (Wasi.host Coreutils.module nan strict) ((fuel+1)+1) m ⟨s, trace⟩ sp g1 fd buf size =
    .ok [.i32 transferred]
      (CatWrappers.store m3 sp g1 s'
        (⟨.imp 10, CatWrappers.args fd ((sp - 16#32) + 8#32) 1#32 ((sp - 16#32) + 4#32),
          m2.pages, some [.i32 0#32]⟩ :: trace)) := by
  rw [Coreutils.f768.eq_succ, Coreutils.f768.n0.eq]
  have call := CatWrappers.write_normal strict nan fuel m2 m3 s s' trace (sp - 16#32) g1
    fd ((sp - 16#32) + 8#32) 1#32 ((sp - 16#32) + 4#32) 0#32 hcall
  simp only [hsize, hptr, optK, call, callRetK, CatWrappers.store, decodeTuple, decodeVal]
  simp only [BitVec.zero_and, beq_self_eq_true, I32.isZero_ofBool, Bool.not_true,
    Bool.cond_false, Coreutils.f768.n1.eq, hout, optK, Coreutils.f768.n2.eq, BitVec.sub_add_cancel]
#print axioms read_transfer
#print axioms write_transfer
end CatPosix
