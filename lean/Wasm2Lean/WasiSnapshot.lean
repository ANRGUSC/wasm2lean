/- The runner's host-filesystem snapshot; deliberately outside the pure host model. -/
import Wasm2Lean.Wasi

namespace Wasm2Lean.Wasi

structure Snapshot where
  files : List File := []
  dirs : List Path := []
  directorySizes : List (Path × Nat) := []

/-- Read a preopened tree before running a command. Directory sizes are the host's
    metadata at intake, not a universal WASI constant. -/
partial def loadSnapshot (d : System.FilePath) (pre : Path := []) : IO Snapshot := do
  let metadata ← d.metadata
  let ents ← d.readDir
  let ents := ents.qsort (fun a b => a.fileName < b.fileName)
  let mut fs : List File := []
  let mut ds : List Path := []
  let mut sizes : List (Path × Nat) := [(pre, metadata.byteSize.toNat)]
  for e in ents do
    let p := pre ++ [e.fileName.toUTF8.toList]
    if (← e.path.isDir) then
      let sub ← loadSnapshot e.path p
      ds := ds ++ [p] ++ sub.dirs
      fs := fs ++ sub.files
      sizes := sizes ++ sub.directorySizes
    else
      fs := fs ++ [⟨p, (← IO.FS.readBinFile e.path).toList, true⟩]
  pure ⟨fs, ds, sizes⟩

end Wasm2Lean.Wasi
