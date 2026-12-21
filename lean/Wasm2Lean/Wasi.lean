/-
  Wasm2Lean.Wasi — a model of WASI preview 1 (`wasi_snapshot_preview1`).

  The model is a `Host` in the sense of the semantics: a function from the arguments
  of a call, the memory of the instance and the state of the system to a result, a
  list of writes into the memory and a new state.  The state is explicit: program
  arguments, environment, what is left of standard input, what was written to
  standard output and standard error, a tree of directories and files below one
  preopened directory, the table of descriptors, a clock and a pseudo-random stream.

  **The interface contract of a call is data.**  `access` gives, for every function
  and arguments, the ranges of the memory the call reads and the ranges it may
  write.  `hcall` runs a call in three steps:

    1. every range of `access` has to be inside the memory; if not, the call is
       refused: it returns `EFAULT`, the memory is unchanged and the state only
       counts the refusal (`State.faults`).  A strict embedder traps instead.
    2. the function of the model computes an error number, a list of writes and a
       new state;
    3. the writes are applied — after checking that each of them is inside a range
       that `access` declared for writing.

  So "a call writes only where its contract says" and "a pointer out of bounds is
  never dereferenced" hold by construction (`hcall_contract`), for every function,
  whatever the function of the model does.

  The two reference runtimes differ on what a refused call does: Node returns an
  error number, wasmtime traps (also for a value outside an enumeration, such as an
  unknown clock).  `host m nan strict` models both.

  What is modelled is listed in `Fn`.  A call of any other import has no semantics
  (`unsupported`), it is never guessed.  Not modelled: symbolic and hard links, file
  times, permissions and general rights enforcement, sockets, polling.
  File growth is bounded by State.maxFileAllocationBytes (16 MiB by default).
  This is a per-file model policy, not a bound on total host memory.
  A path is resolved lexically (`a/../b` is `b` even when `a` does not exist).

  This file is trusted for theorems stated against the model, and for nothing else:
  the lifting certificates and the theorems "for every host" do not depend on it.
-/
import Wasm2Lean.Semantics
import Wasm2Lean.MemLemmas
set_option linter.unusedVariables false
namespace Wasm2Lean
namespace Wasi

/-! ### error numbers -/

def ESUCCESS : Nat := 0
def EACCES : Nat := 2
def EBADF : Nat := 8
def EEXIST : Nat := 20
def EFAULT : Nat := 21
def EFBIG : Nat := 22
def EINVAL : Nat := 28
def EISDIR : Nat := 31
def ENAMETOOLONG : Nat := 37
def ENOENT : Nat := 44
def ENOTDIR : Nat := 54
def ENOTEMPTY : Nat := 55
def ENOTSUP : Nat := 58
def ESPIPE : Nat := 70
def ENOTCAPABLE : Nat := 76

/-! ### the state of the system -/

/-- A path below the preopened directory: its components.  `[]` is the directory itself. -/
abbrev Path := List (List UInt8)

inductive FdKind
  | stdin | stdout | stderr
  /-- a directory -/
  | dir (path : Path)
  /-- an open file: its index in `State.files` -/
  | file (i : Nat)
  deriving DecidableEq, Repr

structure Fd where
  kind : FdKind
  /-- position of the next read or write (files) -/
  pos : Nat := 0
  append : Bool := false
  /-- the descriptor the program was started with for the preopened directory -/
  pre : Bool := false
  deriving DecidableEq, Repr

structure File where
  path : Path
  data : List UInt8
  /-- `false` once unlinked: open descriptors still reach the data, the name is free -/
  live : Bool := true
  deriving DecidableEq, Repr

structure State where
  args : List (List UInt8)
  env : List (List UInt8)
  /-- what is left of standard input -/
  stdin : List UInt8
  /-- standard output and standard error, in the order written -/
  stdout : List UInt8
  stderr : List UInt8
  files : List File
  /-- the directories below the preopened one -/
  dirs : List Path
  /-- Host-observed directory sizes at the snapshot boundary, including `[]` for
      the preopen. No POSIX filesystem allocation rule is assumed. -/
  directorySizes : List (Path × Nat) := []
  /-- Upper bound on each regular file's size after growth by write, pwrite,
      set-size or allocate. A larger snapshot file can be read, overwritten
      within its current length or shrunk without first raising the limit. -/
  maxFileAllocationBytes : Nat := 16 * 1024 * 1024
  /-- the descriptor table: `fds[n]` is descriptor `n` -/
  fds : List (Option Fd)
  /-- name of the preopened directory (descriptor 3) -/
  preopen : List UInt8
  /-- nanoseconds; every reading of a clock advances it -/
  clock : Nat
  /-- state of the pseudo-random stream -/
  rng : Nat
  /-- calls refused because a pointer was out of bounds -/
  faults : Nat
  deriving Repr

/-- The initial state: descriptors 0, 1, 2 are the standard streams and 3 is the
    preopened directory. -/
def State.init (args env : List (List UInt8)) (stdin : List UInt8) (files : List File) (dirs : List Path := [])
    (preopen : List UInt8 := [47]) (clock : Nat := 1700000000000000000) (rng : Nat := 0x9E3779B97F4A7C15)
    (directorySizes : List (Path × Nat) := []) : State :=
  { args := args, env := env, stdin := stdin, stdout := [], stderr := [], files := files, dirs := dirs,
    directorySizes := directorySizes,
    fds := [some ⟨.stdin, 0, false, false⟩, some ⟨.stdout, 0, false, false⟩, some ⟨.stderr, 0, false, false⟩,
            some ⟨.dir [], 0, false, true⟩],
    preopen := preopen, clock := clock, rng := rng, faults := 0 }

/-! ### memory access -/

/-- `n` bytes of the memory from address `a` -/
def bytesAt (m : Mem) (a n : Nat) : List UInt8 := (List.range n).map fun i => m.byte (a + i)

/-- the low `n` bytes of `v`, little endian -/
def le (n v : Nat) : List UInt8 := (List.range n).map fun i => UInt8.ofNat (v / 256 ^ i % 256)

def writeBA (b : ByteArray) (a : Nat) : List UInt8 → ByteArray
  | [] => b
  | x :: xs => writeBA (b.set! a x) (a + 1) xs

/-- the memory with the bytes `bs` written from address `a` -/
def writeBytes (m : Mem) (a : Nat) (bs : List UInt8) : Mem := ⟨writeBA m.bytes a bs, m.maxPages⟩

/-- A write: an address and the bytes that go there. -/
abbrev Write := Nat × List UInt8

def applyWrites (m : Mem) (ws : List Write) : Mem := ws.foldl (fun m w => writeBytes m w.1 w.2) m

/-- The outcome of a call: the error number it returns, what it writes into the memory
    of the caller, and the new state.  `refused`: an argument is outside an
    enumeration of the standard (a strict embedder traps). -/
structure Out where
  errno : Nat
  writes : List Write
  st : State
  refused : Bool := false

def fail (s : State) (e : Nat) : Out := ⟨e, [], s, false⟩

/-- an argument outside an enumeration -/
def badEnum (s : State) : Out := ⟨EINVAL, [], s, true⟩

/-! ### descriptors, paths and files -/

def getFd (s : State) (fd : Nat) : Option Fd := (s.fds[fd]?).getD none

def setFd (s : State) (fd : Nat) (d : Option Fd) : State := { s with fds := s.fds.set fd d }

/-- the lowest free descriptor (the table grows when it is full) -/
def freeFd (fds : List (Option Fd)) : Nat :=
  match fds.findIdx? (fun d => d.isNone) with
  | some i => i
  | none => fds.length

def allocFd (s : State) (d : Fd) : Nat × State :=
  let n := freeFd s.fds
  (n, { s with fds := if n < s.fds.length then s.fds.set n (some d) else s.fds ++ [some d] })

def splitGo : List UInt8 → List UInt8 → List (List UInt8)
  | [], cur => [cur.reverse]
  | x :: r, cur => if x = 47 then cur.reverse :: splitGo r [] else splitGo r (x :: cur)

/-- the components of a path: split at `/`, without empty components and `.` -/
def splitPath (p : List UInt8) : Path := (splitGo p []).filter fun c => !(c == [] || c == [46])

/-- follow the components `cs` from directory `base`; `none`: `..` leaves the
    preopened directory -/
def resolve : Path → Path → Option Path
  | base, [] => some base
  | base, c :: r => if c = [46, 46] then (if base = [] then none else resolve base.dropLast r) else resolve (base ++ [c]) r

def findFile (s : State) (p : Path) : Option Nat :=
  s.files.findIdx? (fun f => f.live && f.path == p)

inductive Ent
  | none | dir | file (i : Nat)

/-- what a path names -/
def lookup (s : State) (p : Path) : Ent :=
  if p = [] ∨ s.dirs.contains p then .dir else
  match findFile s p with
  | some i => .file i
  | none => .none

def isDir (s : State) (p : Path) : Bool := p == [] || s.dirs.contains p

/-- `p` is strictly below `d` -/
def below (d p : Path) : Bool := d.length < p.length && p.take d.length == d

/-- directory `d` has an entry -/
def nonEmpty (s : State) (d : Path) : Bool :=
  s.dirs.any (below d) || s.files.any fun f => f.live && below d f.path

/-- the path with the prefix `old` replaced by `new` (other paths are unchanged) -/
def rebase (old new p : Path) : Path := if p.take old.length == old then new ++ p.drop old.length else p

/-- the path a call names: relative to the directory of descriptor `dirfd` -/
def pathOf (m : Mem) (s : State) (dirfd path n : Nat) : Except Nat Path :=
  match getFd s dirfd with
  | some ⟨.dir base, _, _, _⟩ =>
    match resolve base (splitPath ((List.range n).map fun i => m.byte (path + i))) with
    | some p =>
      -- Splitting paths discards trailing separators. A final slash still
      -- requires a directory, so e.g. unlink("file/") cannot delete "file".
      if n > 0 ∧ m.byte (path + n - 1) = 47 ∧ (findFile s p).isSome then .error ENOTDIR
      else .ok p
    | none => .error ENOTCAPABLE
  | some _ => .error ENOTDIR
  | none => .error EBADF

/-- write `d` into `data` from position `pos` (a gap is filled with zeros) -/
def spliceAt (data : List UInt8) (pos : Nat) (d : List UInt8) : List UInt8 :=
  let pre := data.take pos ++ List.replicate (pos - data.length) 0
  pre ++ d ++ data.drop (pos + d.length)

/-! ### vectors of buffers -/

/-- the `n` (address, length) pairs at `p` -/
def iovecs (m : Mem) (p n : Nat) : List (Nat × Nat) :=
  (List.range n).map fun i => (m.readN (p + 8 * i) 4, m.readN (p + 8 * i + 4) 4)

def iovTotal (v : List (Nat × Nat)) : Nat := (v.map (·.2)).sum

/-- the bytes the buffers hold, in order -/
def gather (m : Mem) (v : List (Nat × Nat)) : List UInt8 := v.flatMap fun b => bytesAt m b.1 b.2

/-- `d` spread over the buffers, in order -/
def scatter : List (Nat × Nat) → List UInt8 → List Write
  | [], _ => []
  | (a, n) :: r, d => (a, d.take n) :: scatter r (d.drop n)

/-! ### the calls -/

/-- write `d` at `at_` of file `i` -/
def fileWrite (s : State) (i at_ : Nat) (d : List UInt8) : State :=
  match s.files[i]? with
  | some f => { s with files := s.files.set i { f with data := spliceAt f.data at_ d } }
  | none => s

/-- Growth is checked on natural numbers, before materializing a sparse gap.
    An already larger snapshot need not be copied or truncated on import. -/
def growthAllowed (s : State) (f : File) (endPos : Nat) : Bool :=
  decide (endPos ≤ s.maxFileAllocationBytes ∨ endPos ≤ f.data.length)

/-- `fd_write(fd, iovs, iovs_len, nwritten)` -/
def fdWrite (m : Mem) (s : State) (fd iovs n nw : Nat) : Out :=
  let d := gather m (iovecs m iovs n)
  match getFd s fd with
  | some ⟨.stdout, _, _, _⟩ => ⟨ESUCCESS, [(nw, le 4 d.length)], { s with stdout := s.stdout ++ d }, false⟩
  | some ⟨.stderr, _, _, _⟩ => ⟨ESUCCESS, [(nw, le 4 d.length)], { s with stderr := s.stderr ++ d }, false⟩
  | some ⟨.file i, pos, app, pre⟩ =>
    match s.files[i]? with
    | some f =>
      if d.isEmpty then ⟨ESUCCESS, [(nw, le 4 0)], s, false⟩ else
      let at_ := if app then f.data.length else pos
      if !growthAllowed s f (at_ + d.length) then fail s EFBIG else
      ⟨ESUCCESS, [(nw, le 4 d.length)], setFd (fileWrite s i at_ d) fd (some ⟨.file i, at_ + d.length, app, pre⟩), false⟩
    | none => fail s EBADF
  | _ => fail s EBADF

/-- `fd_pwrite(fd, iovs, iovs_len, offset, nwritten)`: the position of the descriptor stays.
    Use the Linux append convention: for an append descriptor place the
    bytes at EOF even when an explicit offset was supplied. -/
def fdPwrite (m : Mem) (s : State) (fd iovs n off nw : Nat) : Out :=
  let d := gather m (iovecs m iovs n)
  match getFd s fd with
  | some ⟨.file i, _, app, _⟩ =>
    match s.files[i]? with
    | some f =>
      if d.isEmpty then ⟨ESUCCESS, [(nw, le 4 0)], s, false⟩ else
      let at_ := if app then f.data.length else off
      if !growthAllowed s f (at_ + d.length) then fail s EFBIG else
      ⟨ESUCCESS, [(nw, le 4 d.length)], fileWrite s i at_ d, false⟩
    | none => fail s EBADF
  | some ⟨.dir _, _, _, _⟩ => fail s EBADF
  | some _ => fail s ESPIPE
  | none => fail s EBADF

/-- `fd_read(fd, iovs, iovs_len, nread)` -/
def fdRead (m : Mem) (s : State) (fd iovs n nr : Nat) : Out :=
  let v := iovecs m iovs n
  let want := iovTotal v
  match getFd s fd with
  | some ⟨.stdin, _, _, _⟩ =>
    let d := s.stdin.take want
    ⟨ESUCCESS, scatter v d ++ [(nr, le 4 d.length)], { s with stdin := s.stdin.drop want }, false⟩
  | some ⟨.file i, pos, app, pre⟩ =>
    match s.files[i]? with
    | some f =>
      let d := (f.data.drop pos).take want
      ⟨ESUCCESS, scatter v d ++ [(nr, le 4 d.length)], setFd s fd (some ⟨.file i, pos + d.length, app, pre⟩), false⟩
    | none => fail s EBADF
  | _ => fail s EBADF

/-- `fd_pread(fd, iovs, iovs_len, offset, nread)` -/
def fdPread (m : Mem) (s : State) (fd iovs n off nr : Nat) : Out :=
  let v := iovecs m iovs n
  match getFd s fd with
  | some ⟨.file i, _, _, _⟩ =>
    match s.files[i]? with
    | some f =>
      let d := (f.data.drop off).take (iovTotal v)
      ⟨ESUCCESS, scatter v d ++ [(nr, le 4 d.length)], s, false⟩
    | none => fail s EBADF
  | some ⟨.dir _, _, _, _⟩ => fail s EBADF
  | some _ => fail s ESPIPE
  | none => fail s EBADF

/-- `fd_seek(fd, offset, whence, newoffset)`; `offset` is signed -/
def fdSeek (s : State) (fd : Nat) (off : BitVec 64) (whence p : Nat) : Out :=
  if whence > 2 then badEnum s else
  match getFd s fd with
  | some ⟨.file i, pos, app, pre⟩ =>
    match s.files[i]? with
    | some f =>
      let base : Int := if whence = 0 then 0 else if whence = 1 then pos else f.data.length
      let t := base + off.toInt
      if t < 0 then fail s EINVAL else
      ⟨ESUCCESS, [(p, le 8 t.toNat)], setFd s fd (some ⟨.file i, t.toNat, app, pre⟩), false⟩
    | none => fail s EBADF
  | some ⟨.dir _, _, _, _⟩ => fail s EBADF
  | some _ => fail s ESPIPE
  | none => fail s EBADF

/-- `fd_tell(fd, offset)` -/
def fdTell (s : State) (fd p : Nat) : Out :=
  match getFd s fd with
  | some ⟨.file _, pos, _, _⟩ => ⟨ESUCCESS, [(p, le 8 pos)], s, false⟩
  | some ⟨.dir _, _, _, _⟩ => fail s EBADF
  | some _ => fail s ESPIPE
  | none => fail s EBADF

/-- `fd_close(fd)` -/
def fdClose (s : State) (fd : Nat) : Out :=
  match getFd s fd with
  | some _ => ⟨ESUCCESS, [], setFd s fd none, false⟩
  | none => fail s EBADF

/-- `fd_renumber(from, to)` requires two open slots. Move the entire
    descriptor, including its position, append flag and preopen metadata.
    Replacing an open descriptor never unlinks its file. -/
def fdRenumber (s : State) (src dst : Nat) : Out :=
  match getFd s src, getFd s dst with
  | some d, some _ =>
    if src = dst then ⟨ESUCCESS, [], s, false⟩
    else ⟨ESUCCESS, [], setFd (setFd s src none) dst (some d), false⟩
  | _, _ => fail s EBADF

/-- file types of the standard: unknown 0, directory 3, regular file 4 -/
def filetype : FdKind → Nat
  | .dir _ => 3
  | .file _ => 4
  | _ => 0

/-- every right of the standard (bits 0 to 29) -/
def allRights : Nat := 0x3FFFFFFF

/-- `fd_fdstat_get(fd, stat)`: file type, flags, rights (24 bytes) -/
def fdFdstatGet (s : State) (fd p : Nat) : Out :=
  match getFd s fd with
  | some d =>
    -- Directory descriptors reject seek and tell. Keep these two bits
    -- available for inheritance by regular files opened below them.
    let rights := match d.kind with
      | .dir _ => allRights - (2 ^ 2 + 2 ^ 5)
      | _ => allRights
    ⟨ESUCCESS, [(p, le 2 (filetype d.kind) ++ le 2 (if d.append then 1 else 0) ++ le 4 0 ++ le 8 rights ++ le 8 allRights)], s, false⟩
  | none => fail s EBADF

/-- `fd_fdstat_set_flags(fd, flags)`: only the append flag has a meaning in the model -/
def fdFdstatSetFlags (s : State) (fd flags : Nat) : Out :=
  match getFd s fd with
  | some d => ⟨ESUCCESS, [], setFd s fd (some { d with append := flags % 2 = 1 }), false⟩
  | none => fail s EBADF

/-- The synthetic filesystem uses zero for a directory without host metadata.
    A provided size is a snapshot, not a claim about the backing filesystem's
    allocation algorithm. -/
def dirSize (s : State) (p : Path) : Nat :=
  ((s.directorySizes.find? (fun e => e.1 == p)).map Prod.snd).getD 0

/-- Drop snapshot sizes for directories whose membership changed. -/
def forgetDirSizes (s : State) (ps : List Path) : State :=
  { s with directorySizes := s.directorySizes.filter (fun e => !(ps.contains e.1)) }

/-- Regular file slots are append-only, including after unlink. A slot plus
    one is thus a persistent synthetic inode within this snapshot, including
    across renames. Directories and streams still use zero. -/
def fileInode (i : Nat) : Nat := i + 1

/-- a `filestat` record (64 bytes): device 0, one link, times 0 -/
def filestat (ft size : Nat) (inode : Nat := 0) : List UInt8 :=
  le 8 0 ++ le 8 inode ++ le 8 ft ++ le 8 1 ++ le 8 size ++ le 8 0 ++ le 8 0 ++ le 8 0

/-- `fd_filestat_get(fd, buf)` -/
def fdFilestatGet (s : State) (fd p : Nat) : Out :=
  match getFd s fd with
  | some ⟨.file i, _, _, _⟩ =>
    match s.files[i]? with
    | some f => ⟨ESUCCESS, [(p, filestat 4 f.data.length (fileInode i))], s, false⟩
    | none => fail s EBADF
  | some ⟨.dir q, _, _, _⟩ => ⟨ESUCCESS, [(p, filestat 3 (dirSize s q))], s, false⟩
  | some d => ⟨ESUCCESS, [(p, filestat (filetype d.kind) 0)], s, false⟩
  | none => fail s EBADF

/-- `fd_filestat_set_size(fd, size)`: cut the file, or extend it with zeros -/
def fdFilestatSetSize (s : State) (fd size : Nat) : Out :=
  match getFd s fd with
  | some ⟨.file i, _, _, _⟩ =>
    match s.files[i]? with
    | some f =>
      if !growthAllowed s f size then fail s EFBIG else
      ⟨ESUCCESS, [], { s with files := s.files.set i { f with data := f.data.take size ++ List.replicate (size - f.data.length) 0 } }, false⟩
    | none => fail s EBADF
  | some ⟨.dir _, _, _, _⟩ => fail s EBADF
  | some _ => fail s EINVAL
  | none => fail s EBADF

/-- `fd_allocate` on a virtual regular file. The allocated extent becomes part
    of the logical file, zero-filled where it extends the file. Existing bytes
    and the position of the descriptor are preserved. The model does not
    reserve physical disk blocks; the bound is an explicit host resource policy. -/
def fdAllocate (s : State) (fd off len : Nat) : Out :=
  match getFd s fd with
  | some ⟨.file i, _, _, _⟩ =>
    match s.files[i]? with
    | some f =>
      let last := off + len
      if len = 0 then fail s EINVAL
      else if last ≤ f.data.length then ⟨ESUCCESS, [], s, false⟩
      else if last ≤ s.maxFileAllocationBytes then fdFilestatSetSize s fd last
      else fail s EFBIG
    | none => fail s EBADF
  | some ⟨.dir _, _, _, _⟩ => fail s EBADF
  | some _ => fail s ESPIPE
  | none => fail s EBADF

/-- `fd_prestat_get(fd, buf)`: tag 0 (directory) and the length of its name -/
def fdPrestatGet (s : State) (fd p : Nat) : Out :=
  match getFd s fd with
  | some ⟨.dir _, _, _, true⟩ => ⟨ESUCCESS, [(p, le 4 0 ++ le 4 s.preopen.length)], s, false⟩
  | _ => fail s EBADF

/-- `fd_prestat_dir_name(fd, path, path_len)` -/
def fdPrestatDirName (s : State) (fd p n : Nat) : Out :=
  match getFd s fd with
  | some ⟨.dir _, _, _, true⟩ => if n < s.preopen.length then fail s ENAMETOOLONG else ⟨ESUCCESS, [(p, s.preopen)], s, false⟩
  | _ => fail s EBADF

/-- `path_open(dirfd, dirflags, path, path_len, oflags, rights, rights_inheriting, fdflags, fd)`.
    `oflags`: 1 create, 2 directory, 4 exclusive, 8 truncate.  `fdflags`: 1 append. -/
def pathOpen (m : Mem) (s : State) (dirfd path n oflags fdflags p : Nat) : Out :=
  match pathOf m s dirfd path n with
  | .error e => fail s e
  | .ok q =>
    let creat := oflags % 2 = 1
    let wantDir := oflags / 2 % 2 = 1
    let excl := oflags / 4 % 2 = 1
    let trunc := oflags / 8 % 2 = 1
    let app := fdflags % 2 = 1
    match lookup s q with
    | .dir =>
      if creat ∧ excl then fail s EEXIST else
      let (fd, s1) := allocFd s ⟨.dir q, 0, false, false⟩
      ⟨ESUCCESS, [(p, le 4 fd)], s1, false⟩
    | .file i =>
      if wantDir then fail s ENOTDIR else
      if creat ∧ excl then fail s EEXIST else
      let s0 := if trunc then
          { s with files := s.files.set i { (s.files.getD i ⟨[], [], false⟩) with data := [] } } else s
      let (fd, s1) := allocFd s0 ⟨.file i, 0, app, false⟩
      ⟨ESUCCESS, [(p, le 4 fd)], s1, false⟩
    | .none =>
      if ¬ creat ∨ wantDir ∨ ¬ isDir s q.dropLast then fail s ENOENT else
      let i := s.files.length
      let s0 := forgetDirSizes { s with files := s.files ++ [⟨q, [], true⟩] } [q.dropLast]
      let (fd, s1) := allocFd s0 ⟨.file i, 0, app, false⟩
      ⟨ESUCCESS, [(p, le 4 fd)], s1, false⟩

/-- `path_filestat_get(fd, flags, path, path_len, buf)` -/
def pathFilestatGet (m : Mem) (s : State) (dirfd path n p : Nat) : Out :=
  match pathOf m s dirfd path n with
  | .error e => fail s e
  | .ok q =>
    match lookup s q with
    | .dir => ⟨ESUCCESS, [(p, filestat 3 (dirSize s q))], s, false⟩
    | .file i => ⟨ESUCCESS, [(p, filestat 4 ((s.files.getD i ⟨[], [], false⟩).data.length) (fileInode i))], s, false⟩
    | .none => fail s ENOENT

/-- `path_unlink_file(fd, path, path_len)` -/
def pathUnlinkFile (m : Mem) (s : State) (dirfd path n : Nat) : Out :=
  match pathOf m s dirfd path n with
  | .error e => fail s e
  | .ok q =>
    match lookup s q with
    | .file i =>
      let st := { s with files := s.files.set i { (s.files.getD i ⟨[], [], false⟩) with live := false } }
      ⟨ESUCCESS, [], forgetDirSizes st [q.dropLast], false⟩
    | .dir => fail s EISDIR
    | .none => fail s ENOENT

/-- `path_create_directory(fd, path, path_len)` -/
def pathCreateDirectory (m : Mem) (s : State) (dirfd path n : Nat) : Out :=
  match pathOf m s dirfd path n with
  | .error e => fail s e
  | .ok q =>
    match lookup s q with
    | .none => if isDir s q.dropLast then
        ⟨ESUCCESS, [], forgetDirSizes { s with dirs := s.dirs ++ [q] } [q, q.dropLast], false⟩
      else fail s ENOENT
    | _ => fail s EEXIST

/-- `path_remove_directory(fd, path, path_len)` -/
def pathRemoveDirectory (m : Mem) (s : State) (dirfd path n : Nat) : Out :=
  match pathOf m s dirfd path n with
  | .error e => fail s e
  | .ok q =>
    match lookup s q with
    | .dir =>
      if q = [] then fail s EINVAL else
      if nonEmpty s q then fail s ENOTEMPTY else
      ⟨ESUCCESS, [], forgetDirSizes { s with dirs := s.dirs.filter fun d => !(d == q) } [q, q.dropLast], false⟩
    | .file _ => fail s ENOTDIR
    | .none => fail s ENOENT

/-- everything named below `old` is named below `new` -/
def moveTree (s : State) (old new : Path) : State :=
  { s with dirs := s.dirs.map (rebase old new),
           directorySizes := (s.directorySizes.filter (fun e => e.1 != new)).map
             (fun e => (rebase old new e.1, e.2)),
           files := s.files.map (fun f => if f.live then { f with path := rebase old new f.path } else f),
           fds := s.fds.map (fun d => match d with
             | some ⟨.dir p, a, b, c⟩ => some ⟨.dir (rebase old new p), a, b, c⟩
             | d => d) }

/-- `path_rename(old_fd, old_path, old_len, new_fd, new_path, new_len)` -/
def pathRename (m : Mem) (s : State) (ofd opath on nfd npath nn : Nat) : Out :=
  match pathOf m s ofd opath on, pathOf m s nfd npath nn with
  | .error e, _ => fail s e
  | _, .error e => fail s e
  | .ok p, .ok q =>
    match lookup s p with
    | .none => fail s ENOENT
    | .file i =>
      match lookup s q with
      | .dir => fail s EISDIR
      | .file j =>
        if i = j then ⟨ESUCCESS, [], s, false⟩ else
        let fs := s.files.set j { (s.files.getD j ⟨[], [], false⟩) with live := false }
        ⟨ESUCCESS, [], forgetDirSizes
          { s with files := fs.set i { (fs.getD i ⟨[], [], false⟩) with path := q } } [p.dropLast, q.dropLast], false⟩
      | .none =>
        if ¬ isDir s q.dropLast then fail s ENOENT else
        ⟨ESUCCESS, [], forgetDirSizes
          { s with files := s.files.set i { (s.files.getD i ⟨[], [], false⟩) with path := q } } [p.dropLast, q.dropLast], false⟩
    | .dir =>
      if p = [] ∨ q = [] ∨ below p q then fail s EINVAL else
      match lookup s q with
      | .file _ => fail s ENOTDIR
      | .dir =>
        if p = q then ⟨ESUCCESS, [], s, false⟩ else
        if nonEmpty s q then fail s ENOTEMPTY else
        ⟨ESUCCESS, [], forgetDirSizes
          (moveTree { s with dirs := s.dirs.filter fun d => !(d == q) } p q) [p.dropLast, q.dropLast], false⟩
      | .none =>
        if ¬ isDir s q.dropLast then fail s ENOENT else
        ⟨ESUCCESS, [], forgetDirSizes (moveTree s p q) [p.dropLast, q.dropLast], false⟩

/-- The entries of directory `d`: (name, file type, inode), directories
    first, each kind in the order of creation. Assign inodes before filtering. -/
def entries (s : State) (d : Path) : List (List UInt8 × Nat × Nat) :=
  ((s.dirs.filter fun p => p.dropLast == d && p != []).map fun p => (p.getLastD [], 3, 0)) ++
  (s.files.zipIdx.filterMap fun (f, i) =>
    if f.live && f.path.dropLast == d && f.path != [] then some (f.path.getLastD [], 4, fileInode i)
    else none)

/-- the directory entries from number `k` on, as the standard lays them out: the number
    of the next entry (8 bytes), an inode (8), the length of the name (4), the type (1),
    three bytes of padding, the name -/
def dirents : Nat → List (List UInt8 × Nat × Nat) → List UInt8
  | _, [] => []
  | k, (name, ty, inode) :: r => le 8 (k + 1) ++ le 8 inode ++ le 4 name.length ++ le 1 ty ++ [0, 0, 0] ++ name ++ dirents (k + 1) r

/-- `fd_readdir(fd, buf, buf_len, cookie, bufused)`: as many entries as fit, the last
    one cut when the buffer ends -/
def fdReaddir (s : State) (fd buf len cookie used : Nat) : Out :=
  match getFd s fd with
  | some ⟨.dir d, _, _, _⟩ =>
    let bs := (dirents cookie ((entries s d).drop cookie)).take len
    ⟨ESUCCESS, [(buf, bs), (used, le 4 bs.length)], s, false⟩
  | some _ => fail s ENOTDIR
  | none => fail s EBADF

/-- the size of a list of strings with their terminating zeros -/
def strsSize (l : List (List UInt8)) : Nat := (l.map fun x => x.length + 1).sum

/-- the addresses the strings get when laid out from `buf` -/
def strAddrs (buf : Nat) : List (List UInt8) → List Nat
  | [] => []
  | x :: r => buf :: strAddrs (buf + x.length + 1) r

/-- `args_sizes_get(argc, argv_buf_size)`, `environ_sizes_get` -/
def sizesGet (s : State) (l : List (List UInt8)) (pc ps : Nat) : Out :=
  ⟨ESUCCESS, [(pc, le 4 l.length), (ps, le 4 (strsSize l))], s, false⟩

/-- `args_get(argv, argv_buf)`, `environ_get`: the pointers, then the strings -/
def stringsGet (s : State) (l : List (List UInt8)) (pv pb : Nat) : Out :=
  ⟨ESUCCESS, [(pv, (strAddrs pb l).flatMap (le 4)), (pb, l.flatMap fun x => x ++ [0])], s, false⟩

/-- `clock_res_get(id, resolution)`: one nanosecond for the four clocks of the standard -/
def clockResGet (s : State) (id p : Nat) : Out :=
  if id > 3 then badEnum s else ⟨ESUCCESS, [(p, le 8 1)], s, false⟩

/-- `clock_time_get(id, precision, time)`: the clock, which then advances by one
    microsecond (so that time never stands still for a program that waits on it) -/
def clockTimeGet (s : State) (id p : Nat) : Out :=
  if id > 3 then badEnum s else ⟨ESUCCESS, [(p, le 8 s.clock)], { s with clock := s.clock + 1000 }, false⟩

/-- the pseudo-random stream: a 64-bit linear congruential generator, high byte out -/
def rngNext (x : Nat) : Nat := (x * 6364136223846793005 + 1442695040888963407) % 2 ^ 64

def rngBytes : Nat → Nat → List UInt8 × Nat
  | 0, x => ([], x)
  | n+1, x =>
    let y := rngNext x
    let (r, z) := rngBytes n y
    (UInt8.ofNat (y / 2 ^ 56) :: r, z)

/-- `random_get(buf, buf_len)` -/
def randomGet (s : State) (p n : Nat) : Out :=
  let (bs, x) := rngBytes n s.rng
  ⟨ESUCCESS, [(p, bs)], { s with rng := x }, false⟩

/-- calls on a descriptor that do nothing in the model: `fd_sync`, `fd_datasync`, `fd_advise` -/
def fdNop (s : State) (fd : Nat) : Out :=
  match getFd s fd with
  | some _ => ⟨ESUCCESS, [], s, false⟩
  | none => fail s EBADF

/-! ### the functions of the model and their dispatch -/

inductive Fn
  | argsGet | argsSizesGet | environGet | environSizesGet | clockResGet | clockTimeGet
  | fdAdvise | fdAllocate | fdClose | fdDatasync | fdFdstatGet | fdFdstatSetFlags | fdFilestatGet | fdFilestatSetSize
  | fdPread | fdPrestatGet | fdPrestatDirName | fdPwrite | fdRead | fdReaddir | fdRenumber | fdSeek | fdSync | fdTell | fdWrite
  | pathCreateDirectory | pathFilestatGet | pathOpen | pathRemoveDirectory | pathRename | pathUnlinkFile
  | procExit | randomGet | schedYield
  deriving DecidableEq, Repr

def Fn.names : List (String × Fn) :=
  [("args_get", .argsGet), ("args_sizes_get", .argsSizesGet), ("environ_get", .environGet),
   ("environ_sizes_get", .environSizesGet), ("clock_res_get", .clockResGet), ("clock_time_get", .clockTimeGet),
   ("fd_advise", .fdAdvise), ("fd_allocate", .fdAllocate), ("fd_close", .fdClose), ("fd_datasync", .fdDatasync), ("fd_fdstat_get", .fdFdstatGet),
   ("fd_fdstat_set_flags", .fdFdstatSetFlags), ("fd_filestat_get", .fdFilestatGet),
   ("fd_filestat_set_size", .fdFilestatSetSize), ("fd_pread", .fdPread),
   ("fd_prestat_get", .fdPrestatGet), ("fd_prestat_dir_name", .fdPrestatDirName), ("fd_pwrite", .fdPwrite),
   ("fd_read", .fdRead), ("fd_readdir", .fdReaddir), ("fd_renumber", .fdRenumber),
   ("fd_seek", .fdSeek), ("fd_sync", .fdSync), ("fd_tell", .fdTell), ("fd_write", .fdWrite),
   ("path_create_directory", .pathCreateDirectory), ("path_filestat_get", .pathFilestatGet),
   ("path_open", .pathOpen), ("path_remove_directory", .pathRemoveDirectory), ("path_rename", .pathRename),
   ("path_unlink_file", .pathUnlinkFile),
   ("proc_exit", .procExit), ("random_get", .randomGet), ("sched_yield", .schedYield)]

def strBytes (s : String) : List Nat := s.toUTF8.toList.map (·.toNat)

/-- the same table with the names as bytes, as they are in a module (a closed term: the
    kernel evaluates `Fn.ofImport` on it without unfolding any string function) -/
def Fn.table : List (List Nat × Fn) :=
  [([97, 114, 103, 115, 95, 103, 101, 116], .argsGet),
   ([97, 114, 103, 115, 95, 115, 105, 122, 101, 115, 95, 103, 101, 116], .argsSizesGet),
   ([101, 110, 118, 105, 114, 111, 110, 95, 103, 101, 116], .environGet),
   ([101, 110, 118, 105, 114, 111, 110, 95, 115, 105, 122, 101, 115, 95, 103, 101, 116], .environSizesGet),
   ([99, 108, 111, 99, 107, 95, 114, 101, 115, 95, 103, 101, 116], .clockResGet),
   ([99, 108, 111, 99, 107, 95, 116, 105, 109, 101, 95, 103, 101, 116], .clockTimeGet),
   ([102, 100, 95, 97, 100, 118, 105, 115, 101], .fdAdvise),
   ([102, 100, 95, 97, 108, 108, 111, 99, 97, 116, 101], .fdAllocate),
   ([102, 100, 95, 99, 108, 111, 115, 101], .fdClose),
   ([102, 100, 95, 100, 97, 116, 97, 115, 121, 110, 99], .fdDatasync),
   ([102, 100, 95, 102, 100, 115, 116, 97, 116, 95, 103, 101, 116], .fdFdstatGet),
   ([102, 100, 95, 102, 100, 115, 116, 97, 116, 95, 115, 101, 116, 95, 102, 108, 97, 103, 115], .fdFdstatSetFlags),
   ([102, 100, 95, 102, 105, 108, 101, 115, 116, 97, 116, 95, 103, 101, 116], .fdFilestatGet),
   ([102, 100, 95, 102, 105, 108, 101, 115, 116, 97, 116, 95, 115, 101, 116, 95, 115, 105, 122, 101], .fdFilestatSetSize),
   ([102, 100, 95, 112, 114, 101, 97, 100], .fdPread),
   ([102, 100, 95, 112, 114, 101, 115, 116, 97, 116, 95, 103, 101, 116], .fdPrestatGet),
   ([102, 100, 95, 112, 114, 101, 115, 116, 97, 116, 95, 100, 105, 114, 95, 110, 97, 109, 101], .fdPrestatDirName),
   ([102, 100, 95, 112, 119, 114, 105, 116, 101], .fdPwrite),
   ([102, 100, 95, 114, 101, 97, 100], .fdRead),
   ([102, 100, 95, 114, 101, 97, 100, 100, 105, 114], .fdReaddir),
   ([102, 100, 95, 114, 101, 110, 117, 109, 98, 101, 114], .fdRenumber),
   ([102, 100, 95, 115, 101, 101, 107], .fdSeek),
   ([102, 100, 95, 115, 121, 110, 99], .fdSync),
   ([102, 100, 95, 116, 101, 108, 108], .fdTell),
   ([102, 100, 95, 119, 114, 105, 116, 101], .fdWrite),
   ([112, 97, 116, 104, 95, 99, 114, 101, 97, 116, 101, 95, 100, 105, 114, 101, 99, 116, 111, 114, 121], .pathCreateDirectory),
   ([112, 97, 116, 104, 95, 102, 105, 108, 101, 115, 116, 97, 116, 95, 103, 101, 116], .pathFilestatGet),
   ([112, 97, 116, 104, 95, 111, 112, 101, 110], .pathOpen),
   ([112, 97, 116, 104, 95, 114, 101, 109, 111, 118, 101, 95, 100, 105, 114, 101, 99, 116, 111, 114, 121], .pathRemoveDirectory),
   ([112, 97, 116, 104, 95, 114, 101, 110, 97, 109, 101], .pathRename),
   ([112, 97, 116, 104, 95, 117, 110, 108, 105, 110, 107, 95, 102, 105, 108, 101], .pathUnlinkFile),
   ([112, 114, 111, 99, 95, 101, 120, 105, 116], .procExit),
   ([114, 97, 110, 100, 111, 109, 95, 103, 101, 116], .randomGet),
   ([115, 99, 104, 101, 100, 95, 121, 105, 101, 108, 100], .schedYield)]

/-- `"wasi_snapshot_preview1"` -/
def moduleName : List Nat := [119, 97, 115, 105, 95, 115, 110, 97, 112, 115, 104, 111, 116, 95, 112, 114, 101, 118, 105, 101, 119, 49]

/-- the function of the model an import stands for -/
def Fn.ofImport (i : Import) : Option Fn :=
  if i.module = moduleName then (Fn.table.find? fun p => p.1 = i.name).map (·.2) else none

-- the byte table is the table of names (evaluated when the library is built)
#guard Fn.table == Fn.names.map (fun p => (strBytes p.1, p.2))
#guard moduleName == strBytes "wasi_snapshot_preview1"

/-- the function imports of a module, in index order -/
def funcImports (m : Module) : List Import :=
  m.imports.filter fun i => match i.desc with | .func _ => true | _ => false

/-- the function of the model that import `f` of `m` stands for -/
def fnOf (m : Module) (f : Nat) : Option Fn := ((funcImports m)[f]?).bind Fn.ofImport

/-- A range of the memory: an address and a length. -/
abbrev Range := Nat × Nat

/-- **The interface contract of a call**: what it reads from the memory of the caller
    and where it may write. -/
structure Access where
  reads : List Range := []
  writes : List Range := []

/-- The contract of function `fn` on `args`.  `none`: the arguments do not have the
    types of the standard.  A vector of buffers is itself read from the memory; when
    it is not inside the memory, only the vector is listed (and the call is refused). -/
def access (fn : Fn) (args : List Value) (m : Mem) (s : State) : Option Access :=
  match fn, args with
  | .argsGet, [.i32 a, .i32 b] => some { writes := [(a.toNat, 4 * s.args.length), (b.toNat, strsSize s.args)] }
  | .argsSizesGet, [.i32 a, .i32 b] => some { writes := [(a.toNat, 4), (b.toNat, 4)] }
  | .environGet, [.i32 a, .i32 b] => some { writes := [(a.toNat, 4 * s.env.length), (b.toNat, strsSize s.env)] }
  | .environSizesGet, [.i32 a, .i32 b] => some { writes := [(a.toNat, 4), (b.toNat, 4)] }
  | .clockResGet, [.i32 _, .i32 p] => some { writes := [(p.toNat, 8)] }
  | .clockTimeGet, [.i32 _, .i64 _, .i32 p] => some { writes := [(p.toNat, 8)] }
  | .fdAdvise, [.i32 _, .i64 _, .i64 _, .i32 _] => some {}
  | .fdAllocate, [.i32 _, .i64 _, .i64 _] => some {}
  | .fdClose, [.i32 _] => some {}
  | .fdDatasync, [.i32 _] => some {}
  | .fdFdstatGet, [.i32 _, .i32 p] => some { writes := [(p.toNat, 24)] }
  | .fdFdstatSetFlags, [.i32 _, .i32 _] => some {}
  | .fdFilestatGet, [.i32 _, .i32 p] => some { writes := [(p.toNat, 64)] }
  | .fdFilestatSetSize, [.i32 _, .i64 _] => some {}
  | .fdPread, [.i32 _, .i32 iovs, .i32 n, .i64 _, .i32 nr] =>
    if iovs.toNat + 8 * n.toNat ≤ m.size then
      some { reads := [(iovs.toNat, 8 * n.toNat)], writes := iovecs m iovs.toNat n.toNat ++ [(nr.toNat, 4)] }
    else some { reads := [(iovs.toNat, 8 * n.toNat)] }
  | .fdPrestatGet, [.i32 _, .i32 p] => some { writes := [(p.toNat, 8)] }
  | .fdPrestatDirName, [.i32 _, .i32 p, .i32 n] => some { writes := [(p.toNat, n.toNat)] }
  | .fdPwrite, [.i32 _, .i32 iovs, .i32 n, .i64 _, .i32 nw] =>
    if iovs.toNat + 8 * n.toNat ≤ m.size then
      some { reads := (iovs.toNat, 8 * n.toNat) :: iovecs m iovs.toNat n.toNat, writes := [(nw.toNat, 4)] }
    else some { reads := [(iovs.toNat, 8 * n.toNat)] }
  | .fdRead, [.i32 _, .i32 iovs, .i32 n, .i32 nr] =>
    if iovs.toNat + 8 * n.toNat ≤ m.size then
      some { reads := [(iovs.toNat, 8 * n.toNat)], writes := iovecs m iovs.toNat n.toNat ++ [(nr.toNat, 4)] }
    else some { reads := [(iovs.toNat, 8 * n.toNat)] }
  | .fdReaddir, [.i32 _, .i32 buf, .i32 len, .i64 _, .i32 used] => some { writes := [(buf.toNat, len.toNat), (used.toNat, 4)] }
  | .fdRenumber, [.i32 _, .i32 _] => some {}
  | .fdSeek, [.i32 _, .i64 _, .i32 _, .i32 p] => some { writes := [(p.toNat, 8)] }
  | .fdSync, [.i32 _] => some {}
  | .fdTell, [.i32 _, .i32 p] => some { writes := [(p.toNat, 8)] }
  | .fdWrite, [.i32 _, .i32 iovs, .i32 n, .i32 nw] =>
    if iovs.toNat + 8 * n.toNat ≤ m.size then
      some { reads := (iovs.toNat, 8 * n.toNat) :: iovecs m iovs.toNat n.toNat, writes := [(nw.toNat, 4)] }
    else some { reads := [(iovs.toNat, 8 * n.toNat)] }
  | .pathCreateDirectory, [.i32 _, .i32 path, .i32 n] => some { reads := [(path.toNat, n.toNat)] }
  | .pathFilestatGet, [.i32 _, .i32 _, .i32 path, .i32 n, .i32 p] =>
    some { reads := [(path.toNat, n.toNat)], writes := [(p.toNat, 64)] }
  | .pathOpen, [.i32 _, .i32 _, .i32 path, .i32 n, .i32 _, .i64 _, .i64 _, .i32 _, .i32 p] =>
    some { reads := [(path.toNat, n.toNat)], writes := [(p.toNat, 4)] }
  | .pathRemoveDirectory, [.i32 _, .i32 path, .i32 n] => some { reads := [(path.toNat, n.toNat)] }
  | .pathRename, [.i32 _, .i32 op, .i32 on, .i32 _, .i32 np, .i32 nn] =>
    some { reads := [(op.toNat, on.toNat), (np.toNat, nn.toNat)] }
  | .pathUnlinkFile, [.i32 _, .i32 path, .i32 n] => some { reads := [(path.toNat, n.toNat)] }
  | .randomGet, [.i32 p, .i32 n] => some { writes := [(p.toNat, n.toNat)] }
  | .schedYield, [] => some {}
  | _, _ => none

/-- A call of function `fn` of the model, other than `proc_exit`.  `none`: the
    arguments do not have the types of the standard. -/
def call (fn : Fn) (args : List Value) (m : Mem) (s : State) : Option Out :=
  match fn, args with
  | .argsGet, [.i32 a, .i32 b] => some (stringsGet s s.args a.toNat b.toNat)
  | .argsSizesGet, [.i32 a, .i32 b] => some (sizesGet s s.args a.toNat b.toNat)
  | .environGet, [.i32 a, .i32 b] => some (stringsGet s s.env a.toNat b.toNat)
  | .environSizesGet, [.i32 a, .i32 b] => some (sizesGet s s.env a.toNat b.toNat)
  | .clockResGet, [.i32 id, .i32 p] => some (clockResGet s id.toNat p.toNat)
  | .clockTimeGet, [.i32 id, .i64 _, .i32 p] => some (clockTimeGet s id.toNat p.toNat)
  | .fdAdvise, [.i32 fd, .i64 _, .i64 _, .i32 _] => some (fdNop s fd.toNat)
  | .fdAllocate, [.i32 fd, .i64 off, .i64 len] => some (fdAllocate s fd.toNat off.toNat len.toNat)
  | .fdClose, [.i32 fd] => some (fdClose s fd.toNat)
  | .fdDatasync, [.i32 fd] => some (fdNop s fd.toNat)
  | .fdFdstatGet, [.i32 fd, .i32 p] => some (fdFdstatGet s fd.toNat p.toNat)
  | .fdFdstatSetFlags, [.i32 fd, .i32 fl] => some (fdFdstatSetFlags s fd.toNat fl.toNat)
  | .fdFilestatGet, [.i32 fd, .i32 p] => some (fdFilestatGet s fd.toNat p.toNat)
  | .fdFilestatSetSize, [.i32 fd, .i64 n] => some (fdFilestatSetSize s fd.toNat n.toNat)
  | .fdPread, [.i32 fd, .i32 iovs, .i32 n, .i64 off, .i32 nr] =>
    some (fdPread m s fd.toNat iovs.toNat n.toNat off.toNat nr.toNat)
  | .fdPrestatGet, [.i32 fd, .i32 p] => some (fdPrestatGet s fd.toNat p.toNat)
  | .fdPrestatDirName, [.i32 fd, .i32 p, .i32 n] => some (fdPrestatDirName s fd.toNat p.toNat n.toNat)
  | .fdPwrite, [.i32 fd, .i32 iovs, .i32 n, .i64 off, .i32 nw] =>
    some (fdPwrite m s fd.toNat iovs.toNat n.toNat off.toNat nw.toNat)
  | .fdRead, [.i32 fd, .i32 iovs, .i32 n, .i32 nr] => some (fdRead m s fd.toNat iovs.toNat n.toNat nr.toNat)
  | .fdReaddir, [.i32 fd, .i32 buf, .i32 len, .i64 ck, .i32 used] =>
    some (fdReaddir s fd.toNat buf.toNat len.toNat ck.toNat used.toNat)
  | .fdRenumber, [.i32 src, .i32 dst] => some (fdRenumber s src.toNat dst.toNat)
  | .fdSeek, [.i32 fd, .i64 off, .i32 wh, .i32 p] => some (fdSeek s fd.toNat off wh.toNat p.toNat)
  | .fdSync, [.i32 fd] => some (fdNop s fd.toNat)
  | .fdTell, [.i32 fd, .i32 p] => some (fdTell s fd.toNat p.toNat)
  | .fdWrite, [.i32 fd, .i32 iovs, .i32 n, .i32 nw] => some (fdWrite m s fd.toNat iovs.toNat n.toNat nw.toNat)
  | .pathCreateDirectory, [.i32 dfd, .i32 path, .i32 n] => some (pathCreateDirectory m s dfd.toNat path.toNat n.toNat)
  | .pathFilestatGet, [.i32 dfd, .i32 _, .i32 path, .i32 n, .i32 p] =>
    some (pathFilestatGet m s dfd.toNat path.toNat n.toNat p.toNat)
  | .pathOpen, [.i32 dfd, .i32 _, .i32 path, .i32 n, .i32 ofl, .i64 _, .i64 _, .i32 fdfl, .i32 p] =>
    some (pathOpen m s dfd.toNat path.toNat n.toNat ofl.toNat fdfl.toNat p.toNat)
  | .pathRemoveDirectory, [.i32 dfd, .i32 path, .i32 n] => some (pathRemoveDirectory m s dfd.toNat path.toNat n.toNat)
  | .pathRename, [.i32 ofd, .i32 op, .i32 on, .i32 nfd, .i32 np, .i32 nn] =>
    some (pathRename m s ofd.toNat op.toNat on.toNat nfd.toNat np.toNat nn.toNat)
  | .pathUnlinkFile, [.i32 dfd, .i32 path, .i32 n] => some (pathUnlinkFile m s dfd.toNat path.toNat n.toNat)
  | .randomGet, [.i32 p, .i32 n] => some (randomGet s p.toNat n.toNat)
  | .schedYield, [] => some ⟨ESUCCESS, [], s, false⟩
  | _, _ => none

/-- `proc_exit(code)`.  The call itself changes nothing: the memory, the globals and the
    host state at the exit are those of the moment of the call. -/
def procExit (args : List Value) (mem : Mem) (globals : List Value) (s : State) : HRes State :=
  match args with
  | [.i32 c] => .exit c mem globals s
  | _ => .invalid

def inBounds (m : Mem) (r : Range) : Bool := decide (r.1 + r.2 ≤ m.size)

/-- every range of the contract is inside the memory -/
def Access.ok (a : Access) (m : Mem) : Bool := a.reads.all (inBounds m) && a.writes.all (inBounds m)

/-- the write is inside one range declared for writing -/
def covered (a : Access) (w : Write) : Bool :=
  a.writes.any fun r => decide (r.1 ≤ w.1 ∧ w.1 + w.2.length ≤ r.1 + r.2)

/-- **One call of the model, as the semantics sees it.**  `strict`: a refused call
    traps (wasmtime) instead of returning an error number (Node).

    What stays observable when a call does not return (`hcall_contract`):
    * a call that **traps** has written nothing: the memory, the globals and the host
      state are those before the call (the model applies the writes of a call only when
      the call returns).  A trap is recoverable for the embedder: the next invocation of
      the instance starts from that store and that host state;
    * **`proc_exit`** changes nothing either.  Everything the program did before it stays
      in the host state (standard output and error, files, descriptors) and in the trace,
      and the exit carries the store; by the WASI application ABI the instance is not
      entered again, so only the host state, the trace and the exit code are observed. -/
def hcall (strict : Bool) (fn : Fn) (args : List Value) (mem : Mem) (globals : List Value) (s : State) : HRes State :=
  if fn = .procExit then procExit args mem globals s
  else
    match access fn args mem s with
    | none => .invalid
    | some a =>
      if a.ok mem then
        match call fn args mem s with
        | none => .invalid
        | some o =>
          if o.writes.all (covered a) then
            if strict && o.refused then .trap mem globals s
            else .ok [.i32 (BitVec.ofNat 32 o.errno)] (applyWrites mem o.writes) globals o.st
          else .invalid       -- a write outside the contract: the model has no answer (never observed)
      else if strict then .trap mem globals s
      else .ok [.i32 (BitVec.ofNat 32 EFAULT)] mem globals { s with faults := s.faults + 1 }

/-- **The WASI host of module `m`.**  An import that is not a function of the model has
    no semantics. -/
def host (m : Module) (nan : NanChoice) (strict : Bool := false) : Host State :=
  { call := fun f args mem globals s =>
      match fnOf m f with
      | some fn => hcall strict fn args mem globals s
      | none => .unsupported
    nan := nan
    indirect := none }

/-! ### what every call keeps -/

theorem size_writeBA (b : ByteArray) (a : Nat) (bs : List UInt8) : (writeBA b a bs).size = b.size := by
  induction bs generalizing b a with
  | nil => rfl
  | cons x xs ih => simp only [writeBA]; rw [ih, Mem.ba_size_set!]

theorem get!_writeBA (b : ByteArray) (a : Nat) (bs : List UInt8) (j : Nat) (h : j < a ∨ a + bs.length ≤ j) :
    (writeBA b a bs).get! j = b.get! j := by
  induction bs generalizing b a with
  | nil => rfl
  | cons x xs ih =>
    simp only [writeBA]
    rw [ih _ _ (by simp only [List.length_cons] at h; omega), Mem.ba_get!_set!]
    rw [ite_eq_right (by simp only [List.length_cons] at h; omega)]

@[simp] theorem size_writeBytes (m : Mem) (a : Nat) (bs : List UInt8) : (writeBytes m a bs).size = m.size :=
  size_writeBA _ _ _
@[simp] theorem maxPages_writeBytes (m : Mem) (a : Nat) (bs : List UInt8) :
    (writeBytes m a bs).maxPages = m.maxPages := rfl
theorem byte_writeBytes (m : Mem) (a : Nat) (bs : List UInt8) (j : Nat) (h : j < a ∨ a + bs.length ≤ j) :
    (writeBytes m a bs).byte j = m.byte j := get!_writeBA _ _ _ _ h

@[simp] theorem size_applyWrites (m : Mem) (ws : List Write) : (applyWrites m ws).size = m.size := by
  induction ws generalizing m with
  | nil => rfl
  | cons w ws ih => simp only [applyWrites, List.foldl_cons] at ih ⊢; rw [ih, size_writeBytes]

@[simp] theorem maxPages_applyWrites (m : Mem) (ws : List Write) : (applyWrites m ws).maxPages = m.maxPages := by
  induction ws generalizing m with
  | nil => rfl
  | cons w ws ih => simp only [applyWrites, List.foldl_cons] at ih ⊢; rw [ih, maxPages_writeBytes]

/-- a byte that no write covers is unchanged -/
theorem byte_applyWrites (m : Mem) (ws : List Write) (j : Nat)
    (h : ∀ w, w ∈ ws → j < w.1 ∨ w.1 + w.2.length ≤ j) : (applyWrites m ws).byte j = m.byte j := by
  induction ws generalizing m with
  | nil => rfl
  | cons w ws ih =>
    simp only [applyWrites, List.foldl_cons] at ih ⊢
    rw [ih _ (fun w' hw' => h w' (List.mem_cons_of_mem _ hw')), byte_writeBytes _ _ _ _ (h w List.mem_cons_self)]

theorem procExit_cases (args : List Value) (mem : Mem) (globals : List Value) (s : State) :
    (∃ c, procExit args mem globals s = .exit c mem globals s) ∨ procExit args mem globals s = .invalid := by
  unfold procExit
  split
  · exact Or.inl ⟨_, rfl⟩
  · exact Or.inr rfl

/-- address `j` is outside every range -/
def outside (rs : List Range) (j : Nat) : Prop := ∀ r, r ∈ rs → j < r.1 ∨ r.1 + r.2 ≤ j

/-- where a call may write: the ranges its contract declares (nothing for `proc_exit`
    and for ill-typed arguments) -/
def writeRanges (fn : Fn) (args : List Value) (mem : Mem) (s : State) : List Range :=
  match access fn args mem s with
  | some a => a.writes
  | none => []

theorem outside_covered (a : Access) (ws : List Write) (hc : ws.all (covered a) = true) (j : Nat)
    (hj : outside a.writes j) : ∀ w, w ∈ ws → j < w.1 ∨ w.1 + w.2.length ≤ j := by
  intro w hw
  have h1 := List.all_eq_true.mp hc w hw
  unfold covered at h1
  obtain ⟨r, hr, h2⟩ := List.any_eq_true.mp h1
  have h3 := of_decide_eq_true h2
  have h4 := hj r hr
  omega

/-- **The contract of every call of the model.**  When a call returns:
    the globals, the size of the memory and its page limit are unchanged; there is one
    result; every byte outside the ranges the contract declares for writing is unchanged;
    and when a range of the contract is not inside the memory, nothing of the memory is
    changed at all.  Only `proc_exit` exits, and only a strict host traps; a call that
    exits or traps leaves the memory, the globals and the host state as they were. -/
theorem hcall_contract (strict : Bool) (fn : Fn) (args : List Value) (mem : Mem) (globals : List Value) (s : State) :
    match hcall strict fn args mem globals s with
    | .ok vals mem' globals' _ =>
      globals' = globals ∧ mem'.size = mem.size ∧ mem'.maxPages = mem.maxPages ∧ fn ≠ .procExit ∧ vals.length = 1 ∧
      (∀ j, outside (writeRanges fn args mem s) j → mem'.byte j = mem.byte j) ∧
      (∀ a, access fn args mem s = some a → a.ok mem = false → mem' = mem)
    | .exit _ mem' globals' s' => fn = .procExit ∧ mem' = mem ∧ globals' = globals ∧ s' = s
    | .trap mem' globals' s' => strict = true ∧ mem' = mem ∧ globals' = globals ∧ s' = s
    | _ => True := by
  unfold hcall
  by_cases h : fn = .procExit
  · rw [ite_eq_left h]
    rcases procExit_cases args mem globals s with ⟨c, hc⟩ | hc <;> rw [hc]
    · exact ⟨h, rfl, rfl, rfl⟩
    · trivial
  · rw [ite_eq_right h]
    cases ha : access fn args mem s with
    | none => trivial
    | some a =>
      simp only []
      by_cases hok : a.ok mem = true
      · rw [ite_eq_left hok]
        cases call fn args mem s with
        | none => trivial
        | some o =>
          simp only []
          by_cases hcov : o.writes.all (covered a) = true
          · rw [ite_eq_left hcov]
            by_cases hs : (strict && o.refused) = true
            · rw [ite_eq_left hs]
              simp only [Bool.and_eq_true] at hs
              exact ⟨hs.1, rfl, rfl, rfl⟩
            · rw [ite_eq_right hs]
              refine ⟨rfl, size_applyWrites _ _, maxPages_applyWrites _ _, h, rfl, ?_, ?_⟩
              · intro j hj
                refine byte_applyWrites _ _ _ (outside_covered a _ hcov j ?_)
                simpa only [writeRanges, ha] using hj
              · intro a' ha' hbad
                cases ha'
                rw [hok] at hbad
                cases hbad
          · rw [ite_eq_right hcov]; trivial
      · rw [ite_eq_right hok]
        cases strict with
        | true => exact ⟨rfl, rfl, rfl, rfl⟩
        | false => exact ⟨rfl, rfl, rfl, h, rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩

/-! ### pointers passed to the host -/

/-- **Every pointer passed to the strict host is in bounds.**  When a call of the strict
    model returns, every range its interface contract declares for reading or for
    writing lies inside the memory of the caller.  So a run under the strict host that
    does not trap at a host call has passed no pointer out of bounds; and the theorem
    "function `f` does not trap" against the strict model includes "every pointer `f`
    passes to the host is in bounds". -/
theorem hcall_strict_inBounds (fn : Fn) (args : List Value) (mem : Mem) (globals : List Value) (s : State)
    (vals : List Value) (mem' : Mem) (globals' : List Value) (s' : State)
    (h : hcall true fn args mem globals s = .ok vals mem' globals' s') :
    ∃ a, access fn args mem s = some a ∧ a.ok mem = true := by
  unfold hcall at h
  by_cases hp : fn = .procExit
  · rw [ite_eq_left hp] at h
    rcases procExit_cases args mem globals s with ⟨c, hc⟩ | hc <;> rw [hc] at h <;> cases h
  · rw [ite_eq_right hp] at h
    cases ha : access fn args mem s with
    | none => rw [ha] at h; cases h
    | some a =>
      rw [ha] at h
      simp only [] at h
      by_cases hok : a.ok mem = true
      · exact ⟨a, rfl, hok⟩
      · rw [ite_eq_right hok] at h
        cases h

/-- **The lenient host counts every pointer out of bounds.**  A call that is given a
    range outside the memory returns `EFAULT`, changes neither memory nor globals, and
    adds one to `faults`; the runner reports the counter, so a run with `faults = 0`
    has passed no pointer out of bounds. -/
theorem hcall_lenient_fault (fn : Fn) (args : List Value) (mem : Mem) (globals : List Value) (s : State) (a : Access)
    (hp : fn ≠ .procExit) (ha : access fn args mem s = some a) (hbad : a.ok mem = false) :
    hcall false fn args mem globals s =
      .ok [.i32 (BitVec.ofNat 32 EFAULT)] mem globals { s with faults := s.faults + 1 } := by
  unfold hcall
  rw [ite_eq_right hp, ha]
  simp only [hbad]
  rfl

end Wasi
end Wasm2Lean
