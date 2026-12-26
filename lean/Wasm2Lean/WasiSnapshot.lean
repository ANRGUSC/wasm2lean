/- What the runners `w2lwasi` and `w2llink` share: the snapshot of the host's files that a
   run starts from, and what it leaves behind.  Deliberately outside the pure host model;
   nothing here is part of any proof. -/
import Wasm2Lean.WasiFull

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

def pathStr (root : System.FilePath) (p : Path) : System.FilePath :=
  p.foldl (fun acc c => acc / String.fromUTF8! (ByteArray.mk c.toArray)) root

/-- Write the standard output and error of a finished run to those of this process and, if
    asked, its files, directories and symbolic links below `outDir`. -/
def emit (outDir : Option String) (hs : WasiFull.State) : IO Unit := do
  let out ← IO.getStdout
  out.write (ByteArray.mk hs.base.stdout.toArray)
  out.flush
  let err ← IO.getStderr
  err.write (ByteArray.mk hs.base.stderr.toArray)
  err.flush
  if let some d := outDir then
    IO.FS.createDirAll d
    for p in hs.base.dirs do
      IO.FS.createDirAll (pathStr d p)
    for f in hs.base.files do
      if f.live then
        IO.FS.writeBinFile (pathStr d f.path) (ByteArray.mk f.data.toArray)
    -- a further name of a file is written as a file of its own
    for (p, i) in hs.names do
      if let some f := hs.base.files[i]? then
        IO.FS.writeBinFile (pathStr d p) (ByteArray.mk f.data.toArray)
    for (p, i) in hs.links do
      let t := hs.targets.getD i []
      let r ← IO.Process.output { cmd := "ln", args := #["-s", "--", String.fromUTF8! (ByteArray.mk t.toArray), (pathStr d p).toString] }
      if r.exitCode != 0 then IO.eprintln s!"cannot write the symbolic link {pathStr d p}: {r.stderr}"

end Wasm2Lean.Wasi
