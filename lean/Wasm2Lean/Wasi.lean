/-
  Wasm2Lean.Wasi — a model of WASI preview 1 (`wasi_snapshot_preview1`).

  The model is a `Host` in the sense of the semantics: a function from the arguments
  of a call, the memory of the instance and the state of the system to a result, a
  list of writes into the memory and a new state.  The state is explicit: program
  arguments, environment, what is left of standard input, what was written to
  standard output and standard error, a flat directory of files, the table of
  descriptors, a clock and a pseudo-random stream.

  Every call first checks every pointer it is given.  A pointer out of bounds makes
  the call return `EFAULT` with the memory and the state unchanged; this is the only
  source of `EFAULT`.  A call writes into the memory only through the list of writes
  it returns, so that "what a call may write" is read off its definition.

  What is modelled is listed in `Fn`.  A call of any other import has no semantics
  (`unsupported`), it is never guessed.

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
def EINVAL : Nat := 28
def EISDIR : Nat := 31
def ENAMETOOLONG : Nat := 37
def ENOENT : Nat := 44
def ENOTDIR : Nat := 54
def ENOTSUP : Nat := 58
def ESPIPE : Nat := 70
def ENOTCAPABLE : Nat := 76

/-! ### the state of the system -/

inductive FdKind
  | stdin | stdout | stderr
  /-- the preopened directory -/
  | dir
  /-- an open file: its index in `State.files` -/
  | file (i : Nat)
  deriving DecidableEq, Repr

structure Fd where
  kind : FdKind
  /-- position of the next read or write (files) -/
  pos : Nat := 0
  append : Bool := false
  deriving DecidableEq, Repr

structure File where
  name : List UInt8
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
  /-- the descriptor table: `fds[n]` is descriptor `n` -/
  fds : List (Option Fd)
  /-- name of the preopened directory (descriptor 3) -/
  preopen : List UInt8
  /-- nanoseconds; every reading of a clock advances it -/
  clock : Nat
  /-- state of the pseudo-random stream -/
  rng : Nat
  deriving Repr

/-- The initial state: descriptors 0, 1, 2 are the standard streams and 3 is the
    preopened directory. -/
def State.init (args env : List (List UInt8)) (stdin : List UInt8) (files : List File)
    (preopen : List UInt8 := [47]) (clock : Nat := 1700000000000000000) (rng : Nat := 0x9E3779B97F4A7C15) : State :=
  { args := args, env := env, stdin := stdin, stdout := [], stderr := [], files := files,
    fds := [some ⟨.stdin, 0, false⟩, some ⟨.stdout, 0, false⟩, some ⟨.stderr, 0, false⟩, some ⟨.dir, 0, false⟩],
    preopen := preopen, clock := clock, rng := rng }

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
    of the caller, and the new state. -/
structure Out where
  errno : Nat
  writes : List Write
  st : State

def fail (s : State) (e : Nat) : Out := ⟨e, [], s⟩

/-! ### descriptors and files -/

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

/-- A path relative to the preopened directory, without leading `./` and `/`.  `none`:
    the path leaves the directory (`..`) or names something in a subdirectory, which
    the flat directory of the model does not have. -/
def normPath : Nat → List UInt8 → Option (List UInt8)
  | 0, p => some p
  | n+1, 46 :: 47 :: r => normPath n r        -- "./"
  | n+1, 47 :: r => normPath n r              -- "/"
  | _, p => some p

def cleanPath (p : List UInt8) : Option (List UInt8) :=
  match normPath p.length p with
  | some q => if q.contains 47 ∨ q = [46, 46] then none else some q
  | none => none

def findFile (s : State) (name : List UInt8) : Option Nat :=
  s.files.findIdx? (fun f => f.live && f.name == name)

/-- write `d` into `data` from position `pos` (a gap is filled with zeros) -/
def spliceAt (data : List UInt8) (pos : Nat) (d : List UInt8) : List UInt8 :=
  let pre := data.take pos ++ List.replicate (pos - data.length) 0
  pre ++ d ++ data.drop (pos + d.length)

/-! ### vectors of buffers -/

/-- the `n` (address, length) pairs at `p`; `none` when the array is not in the memory -/
def iovecs (m : Mem) (p n : Nat) : Option (List (Nat × Nat)) :=
  if p + 8 * n ≤ m.size then
    some ((List.range n).map fun i => (m.readN (p + 8 * i) 4, m.readN (p + 8 * i + 4) 4))
  else none

def iovOK (m : Mem) (v : List (Nat × Nat)) : Bool := v.all fun b => decide (b.1 + b.2 ≤ m.size)

def iovTotal (v : List (Nat × Nat)) : Nat := (v.map (·.2)).sum

/-- the bytes the buffers hold, in order -/
def gather (m : Mem) (v : List (Nat × Nat)) : List UInt8 := v.flatMap fun b => bytesAt m b.1 b.2

/-- `d` spread over the buffers, in order -/
def scatter : List (Nat × Nat) → List UInt8 → List Write
  | [], _ => []
  | (a, n) :: r, d => (a, d.take n) :: scatter r (d.drop n)

/-! ### the calls -/

def u32 (v : Value) : Option Nat := match v with | .i32 x => some x.toNat | _ => none
def u64 (v : Value) : Option Nat := match v with | .i64 x => some x.toNat | _ => none

/-- `fd_write(fd, iovs, iovs_len, nwritten)` -/
def fdWrite (m : Mem) (s : State) (fd iovs n nw : Nat) : Out :=
  match iovecs m iovs n with
  | none => fail s EFAULT
  | some v =>
    if ¬ (iovOK m v ∧ nw + 4 ≤ m.size) then fail s EFAULT else
    let d := gather m v
    match getFd s fd with
    | some ⟨.stdout, _, _⟩ => ⟨ESUCCESS, [(nw, le 4 d.length)], { s with stdout := s.stdout ++ d }⟩
    | some ⟨.stderr, _, _⟩ => ⟨ESUCCESS, [(nw, le 4 d.length)], { s with stderr := s.stderr ++ d }⟩
    | some ⟨.file i, pos, app⟩ =>
      match s.files[i]? with
      | some f =>
        let at_ := if app then f.data.length else pos
        let s1 := { s with files := s.files.set i { f with data := spliceAt f.data at_ d } }
        ⟨ESUCCESS, [(nw, le 4 d.length)], setFd s1 fd (some ⟨.file i, at_ + d.length, app⟩)⟩
      | none => fail s EBADF
    | _ => fail s EBADF

/-- `fd_read(fd, iovs, iovs_len, nread)` -/
def fdRead (m : Mem) (s : State) (fd iovs n nr : Nat) : Out :=
  match iovecs m iovs n with
  | none => fail s EFAULT
  | some v =>
    if ¬ (iovOK m v ∧ nr + 4 ≤ m.size) then fail s EFAULT else
    let want := iovTotal v
    match getFd s fd with
    | some ⟨.stdin, _, _⟩ =>
      let d := s.stdin.take want
      ⟨ESUCCESS, scatter v d ++ [(nr, le 4 d.length)], { s with stdin := s.stdin.drop want }⟩
    | some ⟨.file i, pos, app⟩ =>
      match s.files[i]? with
      | some f =>
        let d := (f.data.drop pos).take want
        ⟨ESUCCESS, scatter v d ++ [(nr, le 4 d.length)], setFd s fd (some ⟨.file i, pos + d.length, app⟩)⟩
      | none => fail s EBADF
    | _ => fail s EBADF

/-- `fd_seek(fd, offset, whence, newoffset)`; `offset` is signed -/
def fdSeek (m : Mem) (s : State) (fd : Nat) (off : BitVec 64) (whence p : Nat) : Out :=
  if ¬ (p + 8 ≤ m.size) then fail s EFAULT else
  match getFd s fd with
  | some ⟨.file i, pos, app⟩ =>
    match s.files[i]? with
    | some f =>
      let base : Option Int :=
        if whence = 0 then some 0 else if whence = 1 then some pos else if whence = 2 then some f.data.length else none
      match base with
      | none => fail s EINVAL
      | some b =>
        let t := b + off.toInt
        if t < 0 then fail s EINVAL else
        ⟨ESUCCESS, [(p, le 8 t.toNat)], setFd s fd (some ⟨.file i, t.toNat, app⟩)⟩
    | none => fail s EBADF
  | some ⟨.dir, _, _⟩ => fail s EBADF
  | some _ => fail s ESPIPE
  | none => fail s EBADF

/-- `fd_tell(fd, offset)` -/
def fdTell (m : Mem) (s : State) (fd p : Nat) : Out :=
  if ¬ (p + 8 ≤ m.size) then fail s EFAULT else
  match getFd s fd with
  | some ⟨.file _, pos, _⟩ => ⟨ESUCCESS, [(p, le 8 pos)], s⟩
  | some ⟨.dir, _, _⟩ => fail s EBADF
  | some _ => fail s ESPIPE
  | none => fail s EBADF

/-- `fd_close(fd)` -/
def fdClose (s : State) (fd : Nat) : Out :=
  match getFd s fd with
  | some _ => ⟨ESUCCESS, [], setFd s fd none⟩
  | none => fail s EBADF

/-- file types of the standard: unknown 0, directory 3, regular file 4 -/
def filetype : FdKind → Nat
  | .dir => 3
  | .file _ => 4
  | _ => 0

/-- every right of the standard (bits 0 to 29) -/
def allRights : Nat := 0x3FFFFFFF

/-- `fd_fdstat_get(fd, stat)`: file type, flags, rights (24 bytes) -/
def fdFdstatGet (m : Mem) (s : State) (fd p : Nat) : Out :=
  if ¬ (p + 24 ≤ m.size) then fail s EFAULT else
  match getFd s fd with
  | some d =>
    ⟨ESUCCESS, [(p, le 2 (filetype d.kind) ++ le 2 (if d.append then 1 else 0) ++ le 4 0 ++ le 8 allRights ++ le 8 allRights)], s⟩
  | none => fail s EBADF

/-- `fd_fdstat_set_flags(fd, flags)`: only the append flag has a meaning in the model -/
def fdFdstatSetFlags (s : State) (fd flags : Nat) : Out :=
  match getFd s fd with
  | some d => ⟨ESUCCESS, [], setFd s fd (some { d with append := flags % 2 = 1 })⟩
  | none => fail s EBADF

/-- a `filestat` record (64 bytes): device and inode 0, one link, times 0 -/
def filestat (ft size : Nat) : List UInt8 :=
  le 8 0 ++ le 8 0 ++ le 8 ft ++ le 8 1 ++ le 8 size ++ le 8 0 ++ le 8 0 ++ le 8 0

/-- `fd_filestat_get(fd, buf)` -/
def fdFilestatGet (m : Mem) (s : State) (fd p : Nat) : Out :=
  if ¬ (p + 64 ≤ m.size) then fail s EFAULT else
  match getFd s fd with
  | some ⟨.file i, _, _⟩ =>
    match s.files[i]? with
    | some f => ⟨ESUCCESS, [(p, filestat 4 f.data.length)], s⟩
    | none => fail s EBADF
  | some d => ⟨ESUCCESS, [(p, filestat (filetype d.kind) 0)], s⟩
  | none => fail s EBADF

/-- `fd_prestat_get(fd, buf)`: tag 0 (directory) and the length of its name -/
def fdPrestatGet (m : Mem) (s : State) (fd p : Nat) : Out :=
  if ¬ (p + 8 ≤ m.size) then fail s EFAULT else
  match getFd s fd with
  | some ⟨.dir, _, _⟩ => ⟨ESUCCESS, [(p, le 4 0 ++ le 4 s.preopen.length)], s⟩
  | _ => fail s EBADF

/-- `fd_prestat_dir_name(fd, path, path_len)` -/
def fdPrestatDirName (m : Mem) (s : State) (fd p n : Nat) : Out :=
  if ¬ (p + n ≤ m.size) then fail s EFAULT else
  match getFd s fd with
  | some ⟨.dir, _, _⟩ => if n < s.preopen.length then fail s ENAMETOOLONG else ⟨ESUCCESS, [(p, s.preopen)], s⟩
  | _ => fail s EBADF

/-- `path_open(dirfd, dirflags, path, path_len, oflags, rights, rights_inheriting, fdflags, fd)`.
    `oflags`: 1 create, 2 directory, 4 exclusive, 8 truncate.  `fdflags`: 1 append. -/
def pathOpen (m : Mem) (s : State) (dirfd path n oflags fdflags p : Nat) : Out :=
  if ¬ (path + n ≤ m.size ∧ p + 4 ≤ m.size) then fail s EFAULT else
  match getFd s dirfd with
  | some ⟨.dir, _, _⟩ =>
    match cleanPath (bytesAt m path n) with
    | none => fail s ENOTCAPABLE
    | some name =>
      let creat := oflags % 2 = 1
      let wantDir := oflags / 2 % 2 = 1
      let excl := oflags / 4 % 2 = 1
      let trunc := oflags / 8 % 2 = 1
      let app := fdflags % 2 = 1
      if name = [] ∨ name = [46] then
        -- the directory itself
        let (fd, s1) := allocFd s ⟨.dir, 0, false⟩
        ⟨ESUCCESS, [(p, le 4 fd)], s1⟩
      else
      match findFile s name with
      | some i =>
        if wantDir then fail s ENOTDIR else
        if creat ∧ excl then fail s EEXIST else
        let s0 := if trunc then
            { s with files := s.files.set i { (s.files.getD i ⟨[], [], false⟩) with data := [] } } else s
        let (fd, s1) := allocFd s0 ⟨.file i, 0, app⟩
        ⟨ESUCCESS, [(p, le 4 fd)], s1⟩
      | none =>
        if ¬ creat ∨ wantDir then fail s ENOENT else
        let i := s.files.length
        let s0 := { s with files := s.files ++ [⟨name, [], true⟩] }
        let (fd, s1) := allocFd s0 ⟨.file i, 0, app⟩
        ⟨ESUCCESS, [(p, le 4 fd)], s1⟩
  | some _ => fail s ENOTDIR
  | none => fail s EBADF

/-- `path_filestat_get(fd, flags, path, path_len, buf)` -/
def pathFilestatGet (m : Mem) (s : State) (dirfd path n p : Nat) : Out :=
  if ¬ (path + n ≤ m.size ∧ p + 64 ≤ m.size) then fail s EFAULT else
  match getFd s dirfd with
  | some ⟨.dir, _, _⟩ =>
    match cleanPath (bytesAt m path n) with
    | none => fail s ENOTCAPABLE
    | some name =>
      if name = [] ∨ name = [46] then ⟨ESUCCESS, [(p, filestat 3 0)], s⟩ else
      match findFile s name with
      | some i => ⟨ESUCCESS, [(p, filestat 4 ((s.files.getD i ⟨[], [], false⟩).data.length))], s⟩
      | none => fail s ENOENT
  | some _ => fail s ENOTDIR
  | none => fail s EBADF

/-- `path_unlink_file(fd, path, path_len)` -/
def pathUnlinkFile (m : Mem) (s : State) (dirfd path n : Nat) : Out :=
  if ¬ (path + n ≤ m.size) then fail s EFAULT else
  match getFd s dirfd with
  | some ⟨.dir, _, _⟩ =>
    match cleanPath (bytesAt m path n) with
    | none => fail s ENOTCAPABLE
    | some name =>
      match findFile s name with
      | some i => ⟨ESUCCESS, [], { s with files := s.files.set i { (s.files.getD i ⟨[], [], false⟩) with live := false } }⟩
      | none => fail s ENOENT
  | some _ => fail s ENOTDIR
  | none => fail s EBADF

/-- the size of a list of strings with their terminating zeros -/
def strsSize (l : List (List UInt8)) : Nat := (l.map fun x => x.length + 1).sum

/-- the addresses the strings get when laid out from `buf` -/
def strAddrs (buf : Nat) : List (List UInt8) → List Nat
  | [] => []
  | x :: r => buf :: strAddrs (buf + x.length + 1) r

/-- `args_sizes_get(argc, argv_buf_size)`, `environ_sizes_get` -/
def sizesGet (m : Mem) (s : State) (l : List (List UInt8)) (pc ps : Nat) : Out :=
  if ¬ (pc + 4 ≤ m.size ∧ ps + 4 ≤ m.size) then fail s EFAULT else
  ⟨ESUCCESS, [(pc, le 4 l.length), (ps, le 4 (strsSize l))], s⟩

/-- `args_get(argv, argv_buf)`, `environ_get`: the pointers, then the strings -/
def stringsGet (m : Mem) (s : State) (l : List (List UInt8)) (pv pb : Nat) : Out :=
  if ¬ (pv + 4 * l.length ≤ m.size ∧ pb + strsSize l ≤ m.size) then fail s EFAULT else
  ⟨ESUCCESS, [(pv, (strAddrs pb l).flatMap (le 4)), (pb, l.flatMap fun x => x ++ [0])], s⟩

/-- `clock_res_get(id, resolution)`: one nanosecond for the four clocks of the standard -/
def clockResGet (m : Mem) (s : State) (id p : Nat) : Out :=
  if ¬ (p + 8 ≤ m.size) then fail s EFAULT else
  if id > 3 then fail s EINVAL else ⟨ESUCCESS, [(p, le 8 1)], s⟩

/-- `clock_time_get(id, precision, time)`: the clock, which then advances by one
    microsecond (so that time never stands still for a program that waits on it) -/
def clockTimeGet (m : Mem) (s : State) (id p : Nat) : Out :=
  if ¬ (p + 8 ≤ m.size) then fail s EFAULT else
  if id > 3 then fail s EINVAL else ⟨ESUCCESS, [(p, le 8 s.clock)], { s with clock := s.clock + 1000 }⟩

/-- the pseudo-random stream: a 64-bit linear congruential generator, high byte out -/
def rngNext (x : Nat) : Nat := (x * 6364136223846793005 + 1442695040888963407) % 2 ^ 64

def rngBytes : Nat → Nat → List UInt8 × Nat
  | 0, x => ([], x)
  | n+1, x =>
    let y := rngNext x
    let (r, z) := rngBytes n y
    (UInt8.ofNat (y / 2 ^ 56) :: r, z)

/-- `random_get(buf, buf_len)` -/
def randomGet (m : Mem) (s : State) (p n : Nat) : Out :=
  if ¬ (p + n ≤ m.size) then fail s EFAULT else
  let (bs, x) := rngBytes n s.rng
  ⟨ESUCCESS, [(p, bs)], { s with rng := x }⟩

/-- calls on a descriptor that do nothing in the model: `fd_sync`, `fd_datasync`, `fd_advise` -/
def fdNop (s : State) (fd : Nat) : Out :=
  match getFd s fd with
  | some _ => ⟨ESUCCESS, [], s⟩
  | none => fail s EBADF

/-! ### the functions of the model and their dispatch -/

inductive Fn
  | argsGet | argsSizesGet | environGet | environSizesGet | clockResGet | clockTimeGet
  | fdAdvise | fdClose | fdDatasync | fdFdstatGet | fdFdstatSetFlags | fdFilestatGet
  | fdPrestatGet | fdPrestatDirName | fdRead | fdSeek | fdSync | fdTell | fdWrite
  | pathOpen | pathFilestatGet | pathUnlinkFile | procExit | randomGet | schedYield
  deriving DecidableEq, Repr

def Fn.names : List (String × Fn) :=
  [("args_get", .argsGet), ("args_sizes_get", .argsSizesGet), ("environ_get", .environGet),
   ("environ_sizes_get", .environSizesGet), ("clock_res_get", .clockResGet), ("clock_time_get", .clockTimeGet),
   ("fd_advise", .fdAdvise), ("fd_close", .fdClose), ("fd_datasync", .fdDatasync), ("fd_fdstat_get", .fdFdstatGet),
   ("fd_fdstat_set_flags", .fdFdstatSetFlags), ("fd_filestat_get", .fdFilestatGet),
   ("fd_prestat_get", .fdPrestatGet), ("fd_prestat_dir_name", .fdPrestatDirName), ("fd_read", .fdRead),
   ("fd_seek", .fdSeek), ("fd_sync", .fdSync), ("fd_tell", .fdTell), ("fd_write", .fdWrite),
   ("path_open", .pathOpen), ("path_filestat_get", .pathFilestatGet), ("path_unlink_file", .pathUnlinkFile),
   ("proc_exit", .procExit), ("random_get", .randomGet), ("sched_yield", .schedYield)]

def strBytes (s : String) : List Nat := s.toUTF8.toList.map (·.toNat)

def moduleName : List Nat := strBytes "wasi_snapshot_preview1"

/-- the function of the model an import stands for -/
def Fn.ofImport (i : Import) : Option Fn :=
  if i.module = moduleName then (Fn.names.find? fun p => strBytes p.1 = i.name).map (·.2) else none

/-- the function imports of a module, in index order -/
def funcImports (m : Module) : List Import :=
  m.imports.filter fun i => match i.desc with | .func _ => true | _ => false

/-- the function of the model that import `f` of `m` stands for -/
def fnOf (m : Module) (f : Nat) : Option Fn := ((funcImports m)[f]?).bind Fn.ofImport

/-- A call of function `fn` of the model, other than `proc_exit`.  `none`: the
    arguments do not have the types of the standard. -/
def call (fn : Fn) (args : List Value) (m : Mem) (s : State) : Option Out :=
  match fn, args with
  | .argsGet, [.i32 a, .i32 b] => some (stringsGet m s s.args a.toNat b.toNat)
  | .argsSizesGet, [.i32 a, .i32 b] => some (sizesGet m s s.args a.toNat b.toNat)
  | .environGet, [.i32 a, .i32 b] => some (stringsGet m s s.env a.toNat b.toNat)
  | .environSizesGet, [.i32 a, .i32 b] => some (sizesGet m s s.env a.toNat b.toNat)
  | .clockResGet, [.i32 id, .i32 p] => some (clockResGet m s id.toNat p.toNat)
  | .clockTimeGet, [.i32 id, .i64 _, .i32 p] => some (clockTimeGet m s id.toNat p.toNat)
  | .fdAdvise, [.i32 fd, .i64 _, .i64 _, .i32 _] => some (fdNop s fd.toNat)
  | .fdClose, [.i32 fd] => some (fdClose s fd.toNat)
  | .fdDatasync, [.i32 fd] => some (fdNop s fd.toNat)
  | .fdFdstatGet, [.i32 fd, .i32 p] => some (fdFdstatGet m s fd.toNat p.toNat)
  | .fdFdstatSetFlags, [.i32 fd, .i32 fl] => some (fdFdstatSetFlags s fd.toNat fl.toNat)
  | .fdFilestatGet, [.i32 fd, .i32 p] => some (fdFilestatGet m s fd.toNat p.toNat)
  | .fdPrestatGet, [.i32 fd, .i32 p] => some (fdPrestatGet m s fd.toNat p.toNat)
  | .fdPrestatDirName, [.i32 fd, .i32 p, .i32 n] => some (fdPrestatDirName m s fd.toNat p.toNat n.toNat)
  | .fdRead, [.i32 fd, .i32 iovs, .i32 n, .i32 nr] => some (fdRead m s fd.toNat iovs.toNat n.toNat nr.toNat)
  | .fdSeek, [.i32 fd, .i64 off, .i32 wh, .i32 p] => some (fdSeek m s fd.toNat off wh.toNat p.toNat)
  | .fdSync, [.i32 fd] => some (fdNop s fd.toNat)
  | .fdTell, [.i32 fd, .i32 p] => some (fdTell m s fd.toNat p.toNat)
  | .fdWrite, [.i32 fd, .i32 iovs, .i32 n, .i32 nw] => some (fdWrite m s fd.toNat iovs.toNat n.toNat nw.toNat)
  | .pathOpen, [.i32 dfd, .i32 _, .i32 path, .i32 n, .i32 ofl, .i64 _, .i64 _, .i32 fdfl, .i32 p] =>
    some (pathOpen m s dfd.toNat path.toNat n.toNat ofl.toNat fdfl.toNat p.toNat)
  | .pathFilestatGet, [.i32 dfd, .i32 _, .i32 path, .i32 n, .i32 p] =>
    some (pathFilestatGet m s dfd.toNat path.toNat n.toNat p.toNat)
  | .pathUnlinkFile, [.i32 dfd, .i32 path, .i32 n] => some (pathUnlinkFile m s dfd.toNat path.toNat n.toNat)
  | .randomGet, [.i32 p, .i32 n] => some (randomGet m s p.toNat n.toNat)
  | .schedYield, [] => some ⟨ESUCCESS, [], s⟩
  | _, _ => none

/-- `proc_exit(code)` -/
def procExit (args : List Value) (s : State) : HRes State :=
  match args with
  | [.i32 c] => .exit c s
  | _ => .invalid

/-- one call of the model, as the semantics sees it -/
def hcall (fn : Fn) (args : List Value) (mem : Mem) (globals : List Value) (s : State) : HRes State :=
  if fn = .procExit then procExit args s
  else
    match call fn args mem s with
    | some o => .ok [.i32 (BitVec.ofNat 32 o.errno)] (applyWrites mem o.writes) globals o.st
    | none => .invalid

/-- **The WASI host of module `m`.**  An import that is not a function of the model has
    no semantics. -/
def host (m : Module) (nan : NanChoice) : Host State :=
  { call := fun f args mem globals s =>
      match fnOf m f with
      | some fn => hcall fn args mem globals s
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

theorem procExit_cases (args : List Value) (s : State) :
    (∃ c, procExit args s = .exit c s) ∨ procExit args s = .invalid := by
  unfold procExit
  split
  · exact Or.inl ⟨_, rfl⟩
  · exact Or.inr rfl

/-- **What every call of the model keeps**: the globals, the size of the memory and its
    page limit; and `proc_exit` does not return. -/
theorem hcall_keeps (fn : Fn) (args : List Value) (mem : Mem) (globals : List Value) (s : State) :
    match hcall fn args mem globals s with
    | .ok vals mem' globals' _ =>
      globals' = globals ∧ mem'.size = mem.size ∧ mem'.maxPages = mem.maxPages ∧ fn ≠ .procExit ∧ vals.length = 1
    | .exit _ _ => fn = .procExit
    | .trap _ => False
    | _ => True := by
  unfold hcall
  by_cases h : fn = .procExit
  · rw [ite_eq_left h]
    rcases procExit_cases args s with ⟨c, hc⟩ | hc <;> rw [hc]
    · exact h
    · trivial
  · rw [ite_eq_right h]
    cases call fn args mem s with
    | none => trivial
    | some o => exact ⟨rfl, size_applyWrites _ _, maxPages_applyWrites _ _, h, rfl⟩

end Wasi
end Wasm2Lean
