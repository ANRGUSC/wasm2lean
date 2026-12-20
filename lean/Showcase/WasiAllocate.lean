import Wasm2Lean.WasiContract

namespace Wasm2Lean.Wasi

def exampleFile : File := ⟨[[UInt8.ofNat 120]], [11, 12, 13], true⟩

def allocatedFixture : State :=
  let s := State.init [] [] [] [exampleFile]
  let opened := (allocFd s ⟨.file 0, 2, false, false⟩).2
  { opened with maxFileAllocationBytes := 8 }

example : (fdAllocate allocatedFixture 4 4 3).errno = ESUCCESS := rfl
example : (fdAllocate allocatedFixture 4 4 3).st.files = [⟨exampleFile.path, [11, 12, 13, 0, 0, 0, 0], true⟩] := rfl
example : (fdAllocate allocatedFixture 4 4 3).writes = [] := rfl
example : getFd (fdAllocate allocatedFixture 4 4 3).st 4 = getFd allocatedFixture 4 := rfl
example : (fdAllocate allocatedFixture 4 1 1).st.files = allocatedFixture.files := rfl
example : (fdAllocate allocatedFixture 4 1 0).errno = EINVAL := rfl
example : (fdAllocate allocatedFixture 4 6 3).errno = EFBIG := rfl
example : (fdAllocate allocatedFixture 7 1 1).errno = EBADF := rfl

end Wasm2Lean.Wasi
