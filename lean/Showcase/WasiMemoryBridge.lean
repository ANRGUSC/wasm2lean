/- Host memory bridge for the non-overlapping single-iovec copy proof.
   This does not assert that a guest chose or maintained those addresses. -/
import Wasm2Lean.Wasi
import Showcase.WasiStream

namespace Wasm2Lean.Wasi

theorem get_written_byte (b : ByteArray) (a : Nat) (xs : List UInt8) (i : Nat)
    (fits : a + xs.length ≤ b.size) (hi : i < xs.length) :
    (writeBA b a xs).get! (a + i) = xs[i] := by
  induction xs generalizing b a i with
  | nil => simp at hi
  | cons x xs ih =>
    simp only [writeBA]
    cases i with
    | zero =>
      rw [Nat.add_zero, get!_writeBA _ _ _ _ (Or.inl (by omega)), Mem.ba_get!_set!]
      simp only [List.length_cons] at fits
      rw [ite_eq_left ⟨rfl, by omega⟩]
      rfl
    | succ i =>
      rw [show a + (i + 1) = a + 1 + i by omega]
      have hsize : a + 1 + xs.length ≤ (b.set! a x).size := by
        rw [Mem.ba_size_set!]
        simp only [List.length_cons] at fits
        omega
      exact ih _ _ _ hsize (by simpa using hi)

theorem read_back_written_bytes (m : Mem) (a : Nat) (xs : List UInt8)
    (fits : a + xs.length ≤ m.size) :
    bytesAt (writeBytes m a xs) a xs.length = xs := by
  unfold bytesAt
  apply List.ext_getElem
  · simp
  · intro i hi hix
    simp only [List.getElem_map, List.getElem_range]
    exact get_written_byte m.bytes a xs i fits hix

theorem read_back_unaffected (m : Mem) (a n b : Nat) (xs : List UInt8)
    (apart : a + n ≤ b ∨ b + xs.length ≤ a) :
    bytesAt (writeBytes m b xs) a n = bytesAt m a n := by
  unfold bytesAt
  apply List.map_congr_left
  intro i hi
  rw [List.mem_range] at hi
  exact byte_writeBytes m b xs (a+i) (by omega)

/-- Reading into a single nonaliasing guest buffer really exposes the read
    prefix there, even after the WASI read-count word is written. This is a
    memory-level fact, not just agreement of the host transcripts. -/
theorem input_prefix_in_single_buffer (m : Mem) (s : State) (fd iov nr buf cap : Nat)
    (pos : Nat) (app pre : Bool) (input : getFd s fd = some ⟨.stdin, pos, app, pre⟩)
    (one : iovecs m iov 1 = [(buf, cap)])
    (fits : buf + cap ≤ m.size)
    (apart : buf + cap ≤ nr ∨ nr + 4 ≤ buf) :
    let chunk := s.stdin.take cap
    let after := applyWrites m (fdRead m s fd iov 1 nr).writes
    bytesAt after buf chunk.length = chunk := by
  simp only [stdin_read m s fd iov 1 nr pos app pre input, one, scatter, iovTotal,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
    applyWrites]
  simp only [List.take_take, Nat.min_self]
  let chunk := s.stdin.take cap
  change bytesAt (writeBytes (writeBytes m buf chunk) nr (le 4 chunk.length)) buf chunk.length = chunk
  have hc : chunk.length ≤ cap := by
    simp only [chunk, List.length_take]
    exact Nat.min_le_left _ _
  rw [read_back_unaffected _ _ _ _ _ (by simp only [le, List.length_map, List.length_range]; omega)]
  exact read_back_written_bytes _ _ _ (by omega)

theorem read_back_after_disjoint_writes (m : Mem) (a n : Nat) (ws : List Write)
    (apart : ∀ w, w ∈ ws → a + n ≤ w.1 ∨ w.1 + w.2.length ≤ a) :
    bytesAt (applyWrites m ws) a n = bytesAt m a n := by
  induction ws generalizing m with
  | nil => rfl
  | cons w ws ih =>
    simp only [applyWrites, List.foldl_cons]
    change bytesAt (applyWrites (writeBytes m w.1 w.2) ws) a n = bytesAt m a n
    rw [ih _ (fun v hv => apart v (by simp [hv]))]
    exact read_back_unaffected m a n w.1 w.2 (apart w (by simp))

/-- A single actual modeled read/write pair preserves the copy transcript when
    the guest prepares a single matching output iovec away from the read data.
    The guest must still prove the descriptor setup and the loop control. -/
theorem single_buffer_copy_step (m : Mem) (s : State)
    (inputFd inputIov outFd outIov readCount writeCount buf cap : Nat)
    (ip op : Nat) (ia ib oa ob : Bool)
    (input : getFd s inputFd = some ⟨.stdin, ip, ia, ib⟩)
    (output : getFd s outFd = some ⟨.stdout, op, oa, ob⟩)
    (one : iovecs m inputIov 1 = [(buf, cap)])
    (fits : buf + cap ≤ m.size)
    (apart : buf + cap ≤ readCount ∨ readCount + 4 ≤ buf)
    (guestWrites : List Write)
    (guestApart : ∀ w, w ∈ guestWrites → buf + cap ≤ w.1 ∨ w.1 + w.2.length ≤ buf)
    (copied : iovecs
        (applyWrites (applyWrites m (fdRead m s inputFd inputIov 1 readCount).writes) guestWrites)
        outIov 1 = [(buf, (s.stdin.take cap).length)]) :
    let read := fdRead m s inputFd inputIov 1 readCount
    let m' := applyWrites (applyWrites m read.writes) guestWrites
    let written := fdWrite m' read.st outFd outIov 1 writeCount
    written.st.stdout = s.stdout ++ s.stdin.take cap ∧
    written.st.stdin = s.stdin.drop cap ∧
    written.st.stdout ++ written.st.stdin = s.stdout ++ s.stdin := by
  let read := fdRead m s inputFd inputIov 1 readCount
  let chunk := s.stdin.take cap
  let m' := applyWrites (applyWrites m read.writes) guestWrites
  have chunkSize : chunk.length ≤ cap := by simp only [chunk, List.length_take, Nat.min_le_left]
  have throughGuest : bytesAt m' buf chunk.length = chunk := by
    change bytesAt (applyWrites _ guestWrites) buf chunk.length = chunk
    rw [read_back_after_disjoint_writes _ _ _ guestWrites (fun w hw => by
      rcases guestApart w hw with dl | dr
      · exact Or.inl (by omega)
      · exact Or.inr dr)]
    exact input_prefix_in_single_buffer m s inputFd inputIov readCount buf cap ip ia ib input one fits apart
  have gathered : gather m' (iovecs m' outIov 1) = chunk := by
    rw [copied]
    simpa only [gather, List.flatMap_cons, List.flatMap_nil, List.append_nil, chunk] using throughGuest
  have nextState : read.st = { s with stdin := s.stdin.drop cap } := by
    simp only [read, stdin_read m s inputFd inputIov 1 readCount ip ia ib input,
      one, iovTotal, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
  change (fdWrite m' read.st outFd outIov 1 writeCount).st.stdout = _ ∧
      (fdWrite m' read.st outFd outIov 1 writeCount).st.stdin = _ ∧ _
  have output' : getFd read.st outFd = some ⟨.stdout, op, oa, ob⟩ := by
    rw [nextState]; exact output
  rw [stdout_write m' read.st outFd outIov 1 writeCount op oa ob output', gathered, nextState]
  exact ⟨rfl, rfl, transcript_step s.stdout s.stdin cap⟩

#print axioms single_buffer_copy_step
#print axioms input_prefix_in_single_buffer

end Wasm2Lean.Wasi
