/- Successful modeled calls through a well-formed single iovec.
   Both strict and lenient modes take the same valid path. -/
import Wasm2Lean.Wasi

namespace Wasm2Lean.Wasi

theorem single_stdin_hcall (strict : Bool) (m : Mem) (gs : List Value) (s : State)
    (fd iv used : BitVec 32) (buf cap pos : Nat) (app pre : Bool)
    (descriptor : iv.toNat + 8 ≤ m.size)
    (count : used.toNat + 4 ≤ m.size)
    (fit : buf + cap ≤ m.size)
    (input : getFd s fd.toNat = some ⟨.stdin, pos, app, pre⟩)
    (one : iovecs m iv.toNat 1 = [(buf, cap)]) :
    let chunk := s.stdin.take cap
    hcall strict .fdRead [.i32 fd, .i32 iv, .i32 1#32, .i32 used] m gs s =
      .ok [.i32 0#32] (writeBytes (writeBytes m buf chunk) used.toNat (le 4 chunk.length)) gs
        { s with stdin := s.stdin.drop cap } := by
  have len : min cap s.stdin.length ≤ cap := Nat.min_le_left _ _
  simp [hcall, access, call, fdRead, input, one, descriptor, count, fit, Access.ok,
    inBounds, covered, ESUCCESS, iovTotal, scatter, applyWrites, le, len, List.take_take]

theorem single_stdout_hcall (strict : Bool) (m : Mem) (gs : List Value) (s : State)
    (fd iv used : BitVec 32) (buf cap pos : Nat) (app pre : Bool)
    (descriptor : iv.toNat + 8 ≤ m.size)
    (count : used.toNat + 4 ≤ m.size)
    (fit : buf + cap ≤ m.size)
    (output : getFd s fd.toNat = some ⟨.stdout, pos, app, pre⟩)
    (one : iovecs m iv.toNat 1 = [(buf, cap)]) :
    hcall strict .fdWrite [.i32 fd, .i32 iv, .i32 1#32, .i32 used] m gs s =
      .ok [.i32 0#32] (writeBytes m used.toNat (le 4 cap)) gs
        { s with stdout := s.stdout ++ bytesAt m buf cap } := by
  simp [hcall, access, call, fdWrite, output, one, descriptor, count, fit, Access.ok,
    inBounds, covered, ESUCCESS, gather, bytesAt, applyWrites, le]

#print axioms single_stdin_hcall
#print axioms single_stdout_hcall

end Wasm2Lean.Wasi
