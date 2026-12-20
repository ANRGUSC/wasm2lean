/- A host-side transcript obligation for byte-stream copying. This module
   makes no claim about any particular guest or about alias-free writes
   into guest linear memory. -/
import Wasm2Lean.Wasi

namespace Wasm2Lean.Wasi

/-- The data writes made by a scatter, read in iovec order, cover exactly
    the available prefix up to the total declared capacity. -/
theorem scatter_prefix (v : List (Nat × Nat)) (input : List UInt8) :
    (scatter v input).flatMap Prod.snd = input.take (iovTotal v) := by
  induction v generalizing input with
  | nil => simp [scatter, iovTotal]
  | cons i vs ih =>
    obtain ⟨addr, len⟩ := i
    simp only [scatter, List.flatMap_cons, ih, iovTotal, List.map_cons, List.sum_cons]
    rw [List.take_add]

/-- The modeled stdin read consumes exactly a prefix and returns exactly
    the corresponding scatter and count writes. -/
theorem stdin_read (m : Mem) (s : State) (fd iovs n nr : Nat)
    (pos : Nat) (app pre : Bool) (input : getFd s fd = some ⟨.stdin, pos, app, pre⟩) :
    fdRead m s fd iovs n nr =
      let vectors := iovecs m iovs n
      let count := iovTotal vectors
      let chunk := s.stdin.take count
      ⟨ESUCCESS, scatter vectors chunk ++ [(nr, le 4 chunk.length)],
        { s with stdin := s.stdin.drop count }, false⟩ := by
  simp only [fdRead, input]

/-- The modeled stdout write appends exactly the bytes gathered from the
    guest buffers (which a separate guest proof must connect to stdin). -/
theorem stdout_write (m : Mem) (s : State) (fd iovs n nw : Nat)
    (pos : Nat) (app pre : Bool) (output : getFd s fd = some ⟨.stdout, pos, app, pre⟩) :
    fdWrite m s fd iovs n nw =
      let chunk := gather m (iovecs m iovs n)
      ⟨ESUCCESS, [(nw, le 4 chunk.length)], { s with stdout := s.stdout ++ chunk }, false⟩ := by
  simp only [fdWrite, output]

/-- If a read prefix and an output chunk are the same, moving this chunk
    preserves the full stream transcript. No restriction on stream length. -/
theorem transcript_step (emitted input : List UInt8) (capacity : Nat) :
    (emitted ++ input.take capacity) ++ input.drop capacity = emitted ++ input := by
  simp [List.append_assoc]

#print axioms scatter_prefix
#print axioms stdin_read
#print axioms stdout_write
#print axioms transcript_step

end Wasm2Lean.Wasi
