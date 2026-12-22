import Validated

/-! Differential test driver for the immutable inputs retained by the caller.
`Validated.post_sound` covers the logical post-validator. This IO driver and
the two execution engines are outside the proof. -/
namespace After
def verdict (b : Bool) := if b then "1" else "0"

def evaluate (root : System.FilePath) (i : Nat) : IO Unit := do
  let wire ← IO.FS.readBinFile (root / s!"{i}.json")
  let record ← IO.FS.readBinFile (root / s!"{i}.bin")
  let pins ← IO.FS.readBinFile (root / s!"{i}.pins")
  let upstream := Vesper.Kernel.CLI.checkBytes wire record pins
  let independent := (Validated.post wire record pins).isSome
  IO.println s!"{i} {verdict upstream} {verdict independent}"
end After

#eval show IO Unit from do
  let some root ← IO.getEnv "VESPER_INPUTS" | throw (IO.userError "missing input path")
  let some size ← IO.getEnv "VESPER_COUNT" | throw (IO.userError "missing count")
  let some n := size.toNat? | throw (IO.userError "invalid count")
  for i in [:n] do After.evaluate root i
