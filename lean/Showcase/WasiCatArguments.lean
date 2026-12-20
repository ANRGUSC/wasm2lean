/- Exact initial host layout for the no-options cat acceptance workflow. -/
import Showcase.WasiWordBridge

namespace Wasm2Lean.Wasi

def catInitial (stdin : List UInt8) : State :=
  State.init [[99, 97, 116]] [] stdin [] [] [47]

theorem cat_descriptors (stdin : List UInt8) :
    getFd (catInitial stdin) 0 = some ⟨.stdin, 0, false, false⟩ ∧
    getFd (catInitial stdin) 1 = some ⟨.stdout, 0, false, false⟩ ∧
    getFd (catInitial stdin) 2 = some ⟨.stderr, 0, false, false⟩ ∧
    getFd (catInitial stdin) 3 = some ⟨.dir [], 0, false, true⟩ := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem cat_sizes_ok (strict : Bool) (stdin : List UInt8) (m : Mem)
    (g : List Value) (ac ab : BitVec 32)
    (argcFits : ac.toNat+4 ≤ m.size) (argvFits : ab.toNat+4 ≤ m.size) :
    hcall strict .argsSizesGet [.i32 ac, .i32 ab] m g (catInitial stdin) =
      .ok [.i32 0#32]
        (writeBytes (writeBytes m ac.toNat (le 4 1)) ab.toNat (le 4 4)) g (catInitial stdin) := by
  simp [hcall, access, call, catInitial, State.init, Access.ok, inBounds, covered, sizesGet,
    strsSize, applyWrites, le, argcFits, argvFits, ESUCCESS]

theorem cat_argv_ok (strict : Bool) (stdin : List UInt8) (m : Mem)
    (g : List Value) (av ab : BitVec 32)
    (ptrFits : av.toNat+4 ≤ m.size) (bytesFit : ab.toNat+4 ≤ m.size) :
    hcall strict .argsGet [.i32 av, .i32 ab] m g (catInitial stdin) =
      .ok [.i32 0#32]
        (writeBytes (writeBytes m av.toNat (le 4 ab.toNat)) ab.toNat [99,97,116,0]) g (catInitial stdin) := by
  simp [hcall, access, call, catInitial, State.init, Access.ok, inBounds, covered,
    stringsGet, strsSize, strAddrs, applyWrites, le, ptrFits, bytesFit, ESUCCESS]

theorem cat_environ_sizes_ok (strict : Bool) (stdin : List UInt8) (m : Mem)
    (g : List Value) (ec eb : BitVec 32)
    (countFits : ec.toNat+4 ≤ m.size) (bytesFit : eb.toNat+4 ≤ m.size) :
    hcall strict .environSizesGet [.i32 ec, .i32 eb] m g (catInitial stdin) =
      .ok [.i32 0#32]
        (writeBytes (writeBytes m ec.toNat (le 4 0)) eb.toNat (le 4 0)) g (catInitial stdin) := by
  simp [hcall, access, call, catInitial, State.init, Access.ok, inBounds, covered,
    sizesGet, strsSize, applyWrites, le, countFits, bytesFit, ESUCCESS]

theorem cat_environ_ok (strict : Bool) (stdin : List UInt8) (m : Mem)
    (g : List Value) (ev eb : BitVec 32)
    (ptrFits : ev.toNat ≤ m.size) (bytesFit : eb.toNat ≤ m.size) :
    hcall strict .environGet [.i32 ev, .i32 eb] m g (catInitial stdin) =
      .ok [.i32 0#32] m g (catInitial stdin) := by
  simp [hcall, access, call, catInitial, State.init, Access.ok, inBounds, covered,
    stringsGet, strsSize, strAddrs, applyWrites, writeBytes, writeBA, ptrFits, bytesFit, ESUCCESS]

#print axioms cat_descriptors
#print axioms cat_sizes_ok
#print axioms cat_argv_ok
#print axioms cat_environ_sizes_ok
#print axioms cat_environ_ok
/-- The startup's terminal/stream probes are concrete model observations:
    both standard streams have the model's unknown file type and default rights. -/
theorem cat_fdstat_stdio (strict : Bool) (stdin : List UInt8) (m : Mem)
    (g : List Value) (fd stat : BitVec 32)
    (stdio : fd = 0#32 ∨ fd = 1#32)
    (fits : stat.toNat+24 ≤ m.size) :
    hcall strict .fdFdstatGet [.i32 fd, .i32 stat] m g (catInitial stdin) =
      .ok [.i32 0#32]
        (writeBytes m stat.toNat (le 2 0 ++ le 2 0 ++ le 4 0 ++ le 8 allRights ++ le 8 allRights))
        g (catInitial stdin) := by
  rcases stdio with h | h <;> subst fd <;>
    simp [hcall, access, call, catInitial, State.init, Access.ok, inBounds, covered,
      fdFdstatGet, filetype, getFd, applyWrites, le, fits, ESUCCESS]

#print axioms cat_fdstat_stdio

end Wasm2Lean.Wasi
