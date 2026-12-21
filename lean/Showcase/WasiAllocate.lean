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


/-- Zero-byte transfers beyond EOF do not extend the file or move the cursor.
    The same position must refuse nonempty writes that exceed the growth cap. -/
def sparseFixture : State := setFd allocatedFixture 4 (some ⟨.file 0, 9, false, false⟩)
def oneByte : Mem := ⟨ByteArray.mk #[8, 0, 0, 0, 1, 0, 0, 0, 42], 1⟩

example : (fdWrite oneByte sparseFixture 4 0 0 0).st = sparseFixture := rfl
example : (fdPwrite oneByte sparseFixture 4 0 0 9 0).st = sparseFixture := rfl
example : fdWrite oneByte sparseFixture 4 0 1 0 = fail sparseFixture EFBIG := rfl
example : fdPwrite oneByte sparseFixture 4 0 1 8 0 = fail sparseFixture EFBIG := rfl
example : fdFilestatSetSize sparseFixture 4 9 = fail sparseFixture EFBIG := rfl
example : (fdPwrite oneByte allocatedFixture 4 0 1 7 0).st.files =
    [⟨exampleFile.path, [11, 12, 13, 0, 0, 0, 0, 42], true⟩] := rfl

def oversizedFixture : State := { allocatedFixture with maxFileAllocationBytes := 1 }
example : (fdPwrite oneByte oversizedFixture 4 0 1 2 0).st.files =
    [⟨exampleFile.path, [11, 12, 42], true⟩] := rfl
example : (fdFilestatSetSize oversizedFixture 4 2).errno = ESUCCESS := rfl
example : (fdFilestatSetSize oversizedFixture 4 4).errno = EFBIG := rfl

def appFixture : State := (fdFdstatSetFlags allocatedFixture 4 1).st
example : (fdPwrite oneByte appFixture 4 0 1 0 0).st.files =
    [⟨exampleFile.path, [11, 12, 13, 42], true⟩] := rfl
example : getFd (fdPwrite oneByte appFixture 4 0 1 0 0).st 4 = getFd appFixture 4 := rfl

example : fdRenumber appFixture 4 7 = fail appFixture EBADF := rfl
example : fdRenumber appFixture 7 4 = fail appFixture EBADF := rfl
example : (fdRenumber appFixture 4 4).st = appFixture := rfl
example : getFd (fdRenumber appFixture 4 3).st 3 = getFd appFixture 4 := rfl
example : getFd (fdRenumber appFixture 4 3).st 4 = none := rfl
example : (fdRenumber appFixture 4 3).st.files = appFixture.files := rfl

end Wasm2Lean.Wasi
