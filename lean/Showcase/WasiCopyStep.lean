/- Exact memory states and bytes for a successful, non-overlapping
   single-buffer stdin/stdout exchange. -/
import Showcase.WasiSingleIO
import Showcase.WasiWordBridge

namespace Wasm2Lean.Wasi

def copyOutputCount (s : State) : BitVec 32 := BitVec.ofNat 32 (s.stdin.take 65536).length

theorem copy_output_count_nat (s : State) :
    (copyOutputCount s).toNat = (s.stdin.take 65536).length := by
  have h : (s.stdin.take 65536).length ≤ 65536 := by
    simp only [List.length_take]; exact Nat.min_le_left _ _
  simp only [copyOutputCount, BitVec.toNat_ofNat, Nat.reducePow]
  omega

/-- Guest stack writes that create a POSIX single-iovec argument pair. -/
def putIov (m : Mem) (a : Nat) (buf len : BitVec 32) : Mem :=
  writeBytes (writeBytes m (a+4) (le 4 len.toNat)) a (le 4 buf.toNat)

/-- Guest memory after the modeled read and its read-count write. -/
def copiedIn (m : Mem) (word : Nat) (buf : BitVec 32) (s : State) : Mem :=
  writeBytes (writeBytes m buf.toNat (s.stdin.take 65536)) word (le 4 (s.stdin.take 65536).length)

def afterCopy (s : State) : State :=
  { s with stdin := s.stdin.drop 65536, stdout := s.stdout ++ s.stdin.take 65536 }

/-- Preserves the exact prefix despite the read count and re-used output iovec.
    The bounds are deliberately independent of any particular guest. -/
theorem copied_in_buffer_after_output_iov (m : Mem) (a word : Nat)
    (buf : BitVec 32) (s : State)
    (fits : buf.toNat + 65536 ≤ m.size)
    (apartCount : buf.toNat + 65536 ≤ word ∨ word + 4 ≤ buf.toNat)
    (apartIov : buf.toNat + 65536 ≤ a ∨ a + 8 ≤ buf.toNat) :
    bytesAt (putIov (copiedIn m word buf s) a buf (copyOutputCount s))
      buf.toNat (s.stdin.take 65536).length = s.stdin.take 65536 := by
  have h : (s.stdin.take 65536).length ≤ 65536 := by
    simp only [List.length_take]; exact Nat.min_le_left _ _
  dsimp only [putIov, copiedIn]
  rw [read_back_unaffected _ _ _ _ _ (by simp only [le, List.length_map, List.length_range]; omega),
      read_back_unaffected _ _ _ _ _ (by simp only [le, List.length_map, List.length_range]; omega),
      read_back_unaffected _ _ _ _ _ (by simp only [le, List.length_map, List.length_range]; omega)]
  exact read_back_written_bytes _ _ _ (by omega)

theorem successful_copy_host_pair (strict : Bool) (m : Mem) (gs : List Value)
    (iv word buf : BitVec 32) (s : State) (ip op : Nat) (ia ib oa ob : Bool)
    (input : getFd s 0 = some ⟨.stdin, ip, ia, ib⟩)
    (output : getFd s 1 = some ⟨.stdout, op, oa, ob⟩)
    (iovFits : iv.toNat + 8 ≤ m.size) (countFits : word.toNat + 4 ≤ m.size)
    (fits : buf.toNat + 65536 ≤ m.size)
    (apartCount : buf.toNat + 65536 ≤ word.toNat ∨ word.toNat + 4 ≤ buf.toNat)
    (apartIov : buf.toNat + 65536 ≤ iv.toNat ∨ iv.toNat + 8 ≤ buf.toNat) :
    let beforeRead := putIov m iv.toNat buf 65536#32
    let afterRead := copiedIn beforeRead word.toNat buf s
    let beforeWrite := putIov afterRead iv.toNat buf (copyOutputCount s)
    let sr := { s with stdin := s.stdin.drop 65536 }
    hcall strict .fdRead [.i32 0#32, .i32 iv, .i32 1#32, .i32 word] beforeRead gs s =
      .ok [.i32 0#32] afterRead gs sr ∧
    hcall strict .fdWrite [.i32 1#32, .i32 iv, .i32 1#32, .i32 word] beforeWrite gs sr =
      .ok [.i32 0#32] (writeBytes beforeWrite word.toNat (le 4 (s.stdin.take 65536).length)) gs (afterCopy s) := by
  dsimp only
  have h : (s.stdin.take 65536).length ≤ 65536 := by
    simp only [List.length_take]; exact Nat.min_le_left _ _
  have readIov := single_iovec_after_two_words m iv.toNat buf 65536#32 iovFits
  have writeFits : iv.toNat + 8 ≤ (copiedIn (putIov m iv.toNat buf 65536#32) word.toNat buf s).size := by
    simpa only [copiedIn, putIov, size_writeBytes]
  have writeIov := single_iovec_after_two_words _ iv.toNat buf (copyOutputCount s) writeFits
  have readOK := single_stdin_hcall strict (putIov m iv.toNat buf 65536#32) gs s
    0#32 iv word buf.toNat 65536 ip ia ib (by simpa [putIov]) (by simpa [putIov]) (by simpa [putIov])
    (by simpa using input) (by simpa [putIov] using readIov)
  refine ⟨readOK, ?_⟩
  have writeOK := single_stdout_hcall strict
    (putIov (copiedIn (putIov m iv.toNat buf 65536#32) word.toNat buf s) iv.toNat buf (copyOutputCount s))
    gs { s with stdin := s.stdin.drop 65536 } 1#32 iv word buf.toNat (s.stdin.take 65536).length op oa ob
    (by simpa only [putIov, copiedIn, size_writeBytes] using iovFits)
    (by simpa only [putIov, copiedIn, size_writeBytes] using countFits)
    (by simp only [putIov, copiedIn, size_writeBytes]; omega)
    (by simpa [getFd] using output) (by simpa only [putIov, copy_output_count_nat] using writeIov)
  have memory := copied_in_buffer_after_output_iov (putIov m iv.toNat buf 65536#32) iv.toNat word.toNat
    buf s (by simpa only [putIov, size_writeBytes] using fits) apartCount apartIov
  rwa [memory] at writeOK

#print axioms copied_in_buffer_after_output_iov
#print axioms successful_copy_host_pair

end Wasm2Lean.Wasi
