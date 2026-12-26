/-
  Wasm2Lean.WasiFull — all 46 functions of WASI preview 1, over the model of `Wasm2Lean.Wasi`.

  `Wasm2Lean.Wasi` models 34 functions.  This file adds the other 12 and does not touch
  the first model, so every theorem and every certificate stated for `Wasi.host` stays as
  it is.  The state here (`State`) contains the state there (`State.base`) and what the
  12 functions need: symbolic links, further names of a file (hard links), times of last
  access, modification and change, and how a descriptor was opened.

  The host has a switch, `rich`:

  * `rich = false`: the 34 functions are those of `Wasi`, unchanged (`hcall_base`; for a
    whole run `Wasm2Lean.HostMap`).  Of the 12, `poll_oneoff` waits on the clock and the
    descriptors, the sockets answer `ENOTSOCK`, and links, times and rights answer
    `ENOTSUP`, as a system does whose files have none.
  * `rich = true`: links and times exist, and the functions of the first group see them.
    A path is walked component by component and links are followed (`walk`); a descriptor
    that was not opened for reading or for writing refuses it; `fd_filestat_get` and
    `path_filestat_get` give times and the number of names; `fd_readdir` begins with `.`
    and `..`.  Every other call is still answered by the code of `Wasi` (`viaBase`).

  Where Node and wasmtime differ, the answer is the one the official test suite asks for;
  docs/WASI_SEMANTICS.md lists the cases.

  The interface contract is data, as in `Wasi`: `access` says what a call reads and may
  write, `hcall` refuses a range outside the memory, and a call writes only where its
  contract says (`hcall_contract`, `call_covered`).

  There are no sockets: a socket can only come from the embedder, and this one gives none.

  This file is trusted for theorems stated against this model, and for nothing else.
-/
import Wasm2Lean.Wasi
set_option linter.unusedVariables false
namespace Wasm2Lean
namespace WasiFull
open Wasi

def EBUSY : Nat := 10
def ELOOP : Nat := 32
def ENOTSOCK : Nat := 57
def EPERM : Nat := 63

/-! ### the state -/

/-- times of last access, of last modification and of last change, in nanoseconds -/
structure Times where
  a : Nat
  m : Nat
  c : Nat
  deriving DecidableEq, Repr

/-- what carries times: a file or a symbolic link by its index, a directory by its name -/
inductive Node
  | file (i : Nat)
  | link (i : Nat)
  | dir (p : Path)
  deriving DecidableEq, Repr

/-- how a descriptor was opened -/
structure Mode where
  read : Bool
  write : Bool
  /-- the descriptor flags it was opened with; the append flag is kept in `Wasi.Fd` -/
  flags : Nat
  deriving DecidableEq, Repr

structure State where
  base : Wasi.State
  /-- the targets of the symbolic links made so far -/
  targets : List (List UInt8) := []
  /-- the names of symbolic links: name and index in `targets` -/
  links : List (Path × Nat) := []
  /-- further names of files (hard links): name and index in `Wasi.State.files` -/
  names : List (Path × Nat) := []
  /-- the times that differ from `t0` -/
  times : List (Node × Times) := []
  /-- the descriptors opened by `path_open` -/
  modes : List (Nat × Mode) := []
  /-- the times of everything that was there at the start -/
  t0 : Nat
  deriving Repr

def State.init (b : Wasi.State) : State := { base := b, t0 := b.clock }

def now (s : State) : Nat := s.base.clock

def timesOf (s : State) (n : Node) : Times :=
  match s.times.find? (fun e => e.1 == n) with
  | some e => e.2
  | none => ⟨s.t0, s.t0, s.t0⟩

def dropTimes (s : State) (n : Node) : State := { s with times := s.times.filter fun e => !(e.1 == n) }

def setTimes (s : State) (n : Node) (t : Times) : State :=
  { s with times := (n, t) :: s.times.filter fun e => !(e.1 == n) }

/-- `n` was modified now -/
def touch (s : State) (n : Node) : State := setTimes s n { timesOf s n with m := now s, c := now s }

/-- `n` was created now -/
def born (s : State) (n : Node) : State := setTimes s n ⟨now s, now s, now s⟩

def modeOf (s : State) (fd : Nat) : Mode :=
  match s.modes.find? (fun e => e.1 == fd) with
  | some e => e.2
  | none => ⟨true, true, 0⟩

def dropMode (s : State) (fd : Nat) : State := { s with modes := s.modes.filter fun e => !(e.1 == fd) }

def setMode (s : State) (fd : Nat) (md : Mode) : State :=
  { s with modes := (fd, md) :: s.modes.filter fun e => !(e.1 == fd) }

/-! ### names -/

/-- what a name without `..` and without links on the way stands for -/
inductive At
  | none
  | dir
  /-- file `i`; `further`: the name is one of `State.names` -/
  | file (i : Nat) (further : Bool)
  | link (i : Nat) (target : List UInt8)

def look (s : State) (p : Path) : At :=
  match s.links.find? (fun e => e.1 == p) with
  | some e => .link e.2 (s.targets.getD e.2 [])
  | none =>
    match s.names.find? (fun e => e.1 == p) with
    | some e => .file e.2 true
    | none =>
      match lookup s.base p with
      | .dir => .dir
      | .file i => .file i false
      | .none => .none

/-- Walk the components `cs` from directory `base`, without ever leaving directory `root`.  Everything on the way has to be a
    directory or a link to one; a link in the last place is followed when `follow` says so.
    The number bounds the components passed: a cycle of links ends in `ELOOP`. -/
def walk (s : State) (root : Path) (follow : Bool) : Nat → Path → Path → Except Nat Path
  | _, base, [] => .ok base
  | 0, _, _ :: _ => .error ELOOP
  | n+1, base, c :: r =>
    if c = [46, 46] then (if base = root then .error EPERM else walk s root follow n base.dropLast r)
    else
      match look s (base ++ [c]) with
      | .link _ t =>
        if r = [] ∧ follow = false then .ok (base ++ [c])
        else if t.head? = some 47 then .error EPERM
        else walk s root follow n base (splitPath t ++ r)
      | .dir => walk s root follow n (base ++ [c]) r
      | .file _ _ => if r = [] then .ok (base ++ [c]) else .error ENOTDIR
      | .none => if r = [] then .ok (base ++ [c]) else .error ENOENT

/-- a place a path names; `slash`: the path ends with a slash -/
structure Loc where
  path : Path
  slash : Bool

/-- The place that the `n` bytes at `path` name, in the directory of descriptor `dirfd`.
    `follow` says whether a link in the last place is followed, given whether the path ends
    with a slash.  What a slash after a file means is for the caller to say (`onFile`). -/
def locate (m : Mem) (s : State) (dirfd path n : Nat) (follow : Bool → Bool) : Except Nat Loc :=
  match getFd s.base dirfd with
  | none => .error EBADF
  | some d =>
    match d.kind with
    | .dir base =>
      let bs := bytesAt m path n
      let slash := bs.getLast? == some 47
      if n = 0 then .error ENOENT
      else if bs.head? = some 47 then .error EPERM
      else if bs.contains 0 then .error EINVAL
      else
        match walk s base (follow slash) (n + 256) base (splitPath bs) with
        | .error e => .error e
        | .ok p => .ok ⟨p, slash⟩
    | _ => .error ENOTDIR

/-- the path ends with a slash and names something that is not a directory -/
def onFile (s : State) (l : Loc) : Bool :=
  l.slash && match look s l.path with | .file _ _ | .link _ _ => true | _ => false

/-- directory `d` has an entry -/
def filled (s : State) (d : Path) : Bool :=
  nonEmpty s.base d || s.names.any (fun e => below d e.1) || s.links.any (fun e => below d e.1)

/-- the directory that holds the name `p` has changed -/
def touchParent (s : State) (p : Path) : State :=
  touch { s with base := forgetDirSizes s.base [p.dropLast] } (.dir p.dropLast)

/-- Take the name `p` of file `i` away.  The file goes on under another name if it has one;
    the last name gone, only open descriptors still reach it. -/
def dropName (s : State) (p : Path) (i : Nat) (further : Bool) : State :=
  let set (g : File → File) : Wasi.State :=
    { s.base with files := s.base.files.set i (g (s.base.files.getD i ⟨[], [], false⟩)) }
  if further then { s with names := s.names.filter fun e => !(e.1 == p) }
  else
    match s.names.find? (fun e => e.2 == i) with
    | some e => { s with base := set (fun f => { f with path := e.1 }), names := s.names.filter fun x => !(x.1 == e.1) }
    | none => { s with base := set (fun f => { f with live := false }) }

def dropLink (s : State) (p : Path) : State := { s with links := s.links.filter fun e => !(e.1 == p) }

/-- take away the name `p` of whatever `x` says it stands for, unless that is a directory -/
def dropAt (s : State) (p : Path) : At → State
  | .file i further => dropName s p i further
  | .link _ _ => dropLink s p
  | _ => s

/-! ### file status -/

structure Stat where
  type : Nat
  inode : Nat
  nlink : Nat
  size : Nat
  times : Times

/-- the `filestat` record: 64 bytes, device 0 -/
def Stat.bytes (x : Stat) : List UInt8 :=
  le 8 0 ++ le 8 x.inode ++ le 8 x.type ++ le 8 x.nlink ++ le 8 x.size ++ le 8 x.times.a ++ le 8 x.times.m ++ le 8 x.times.c

def statFile (s : State) (i : Nat) : Stat :=
  let f := s.base.files.getD i ⟨[], [], false⟩
  ⟨4, fileInode i, (if f.live then 1 else 0) + (s.names.filter fun e => e.2 == i).length, f.data.length, timesOf s (.file i)⟩

def statDir (s : State) (p : Path) : Stat := ⟨3, 0, 1, dirSize s.base p, timesOf s (.dir p)⟩

/-- the inode of a symbolic link; files count from 1 (`Wasi.fileInode`) -/
def linkInode (i : Nat) : Nat := 2 ^ 32 + i

def fdStat (s : State) (fd : Nat) : Except Nat (Stat × State) :=
  match getFd s.base fd with
  | some d =>
    match d.kind with
    | .file i => .ok (statFile s i, s)
    | .dir p => .ok (statDir s p, s)
    | k => .ok (⟨filetype k, 0, 1, 0, ⟨0, 0, 0⟩⟩, s)
  | none => .error EBADF

/-- `path_filestat_get`; bit 0 of `flags`: follow a link in the last place -/
def pathStat (m : Mem) (s : State) (dirfd flags path n : Nat) : Except Nat (Stat × State) :=
  match locate m s dirfd path n (flags.testBit 0 || ·) with
  | .error e => .error e
  | .ok l =>
    if onFile s l then .error ENOTDIR else
    match look s l.path with
    | .none => .error ENOENT
    | .dir => .ok (statDir s l.path, s)
    | .file i _ => .ok (statFile s i, s)
    | .link i t => .ok (⟨7, linkInode i, (s.links.filter fun e => e.2 == i).length, t.length, timesOf s (.link i)⟩, s)

/-- the sum of the bits `bs` -/
def bits (bs : List Nat) : Nat := (bs.map fun b => 2 ^ b).sum

/-- the rights of the preopened directory: every operation on paths but setting a size,
    reading the directory, its status and times -/
def dirRights : Nat := bits [9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 23, 24, 25, 26]

/-- the rights that what is opened below it can have -/
def dirInheriting : Nat := dirRights + bits [0, 1, 2, 3, 4, 5, 6, 7, 8, 22, 27]

structure FdStat where
  type : Nat
  flags : Nat
  rights : Nat
  inheriting : Nat

/-- the `fdstat` record: 24 bytes -/
def FdStat.bytes (x : FdStat) : List UInt8 := le 2 x.type ++ le 2 x.flags ++ le 4 0 ++ le 8 x.rights ++ le 8 x.inheriting

/-- `fd_fdstat_get`.  Rights are reported and, apart from reading and writing, not enforced. -/
def fdFdstat (s : State) (fd : Nat) : Except Nat (FdStat × State) :=
  match getFd s.base fd with
  | some d =>
    let md := modeOf s fd
    match d.kind with
    | .dir _ =>
      if d.pre then .ok (⟨3, 0, dirRights, dirInheriting⟩, s)
      else .ok (⟨3, md.flags / 2 * 2, dirRights + bits [1], dirInheriting⟩, s)
    | .file _ =>
      let r := allRights - (if md.read then 0 else bits [1, 14]) - (if md.write then 0 else bits [6])
      .ok (⟨4, md.flags / 2 * 2 + (if d.append then 1 else 0), r, r⟩, s)
    | k => .ok (⟨filetype k, if d.append then 1 else 0, allRights, allRights⟩, s)
  | none => .error EBADF

/-! ### paths -/

/-- `path_open`: `flags` bit 0 follows a link in the last place; `oflags` 1 create,
    2 directory, 4 exclusive, 8 truncate; `rights` bit 1 read, bit 6 write; `fdflags` 1 append.
    What is not opened for writing can be read. -/
def openAt (m : Mem) (s : State) (dirfd flags path n oflags rights fdflags : Nat) : Except Nat (Nat × State) :=
  let creat := oflags.testBit 0
  let wantDir := oflags.testBit 1
  let excl := oflags.testBit 2
  let trunc := oflags.testBit 3
  let md : Mode := ⟨rights.testBit 1 || !rights.testBit 6, rights.testBit 6 || creat || trunc, fdflags⟩
  let app := fdflags.testBit 0
  let enter (s : State) (d : Wasi.Fd) : Except Nat (Nat × State) :=
    let r := allocFd s.base d
    .ok (r.1, setMode { s with base := r.2 } r.1 md)
  if wantDir && (creat || excl || trunc) then .error EINVAL else
  match locate m s dirfd path n (fun slash => !(creat && (slash || excl)) && (flags.testBit 0 || slash)) with
  | .error e => .error e
  | .ok l =>
    if creat && l.slash then .error EISDIR
    else if onFile s l then .error ENOTDIR else
    match look s l.path with
    | .link _ _ => .error (if creat && excl then EEXIST else ELOOP)
    | .dir =>
      if creat && excl then .error EEXIST
      else if md.write then .error EISDIR
      else enter s ⟨.dir l.path, 0, false, false⟩
    | .file i _ =>
      if wantDir then .error ENOTDIR
      else if creat && excl then .error EEXIST
      else
        let s1 := if trunc then
            touch { s with base := { s.base with files := s.base.files.set i { (s.base.files.getD i ⟨[], [], false⟩) with data := [] } } } (.file i)
          else s
        enter s1 ⟨.file i, 0, app, false⟩
    | .none =>
      if !creat then .error ENOENT
      else
        let i := s.base.files.length
        let s1 := born { s with base := { s.base with files := s.base.files ++ [⟨l.path, [], true⟩] } } (.file i)
        enter (touchParent s1 l.path) ⟨.file i, 0, app, false⟩

def mkdirAt (m : Mem) (s : State) (dirfd path n : Nat) : Except Nat State :=
  match locate m s dirfd path n (fun _ => false) with
  | .error e => .error e
  | .ok l =>
    match look s l.path with
    | .none =>
      let b := forgetDirSizes { s.base with dirs := s.base.dirs ++ [l.path] } [l.path]
      .ok (touchParent (born { s with base := b } (.dir l.path)) l.path)
    | _ => .error EEXIST

def rmdirAt (m : Mem) (s : State) (dirfd path n : Nat) : Except Nat State :=
  match locate m s dirfd path n (fun _ => false) with
  | .error e => .error e
  | .ok l =>
    match look s l.path with
    | .none => .error ENOENT
    | .dir =>
      if l.path = [] then .error EINVAL
      else if filled s l.path then .error ENOTEMPTY
      else
        let b := forgetDirSizes { s.base with dirs := s.base.dirs.filter fun d => !(d == l.path) } [l.path]
        .ok (touchParent (dropTimes { s with base := b } (.dir l.path)) l.path)
    | _ => .error ENOTDIR

def unlinkAt (m : Mem) (s : State) (dirfd path n : Nat) : Except Nat State :=
  match locate m s dirfd path n (fun _ => false) with
  | .error e => .error e
  | .ok l =>
    if onFile s l then .error ENOTDIR else
    match look s l.path with
    | .none => .error ENOENT
    | .dir => .error EISDIR
    | x => .ok (touchParent (dropAt s l.path x) l.path)

/-- everything named below `old` is named below `new` -/
def moveDir (s : State) (old new : Path) : State :=
  { s with base := moveTree s.base old new
           links := s.links.map fun e => (rebase old new e.1, e.2)
           names := s.names.map fun e => (rebase old new e.1, e.2)
           times := s.times.map fun e => (match e.1 with | .dir p => .dir (rebase old new p) | n => n, e.2) }

/-- `path_rename` of the place `p` to the place `q` -/
def rename (s : State) (p q : Path) : Except Nat State :=
  let done (s : State) : Except Nat State := .ok (touchParent (touchParent s p) q)
  match look s p, look s q with
  | .none, _ => .error ENOENT
  | .dir, x =>
    if below p q then .error EINVAL
    else if p = q then .ok s
    else
      match x with
      | .none => done (moveDir s p q)
      | .dir =>
        if filled s q then .error ENOTEMPTY
        else done (moveDir (dropTimes { s with base := { s.base with dirs := s.base.dirs.filter fun d => !(d == q) } } (.dir q)) p q)
      | _ => .error ENOTDIR
  | _, .dir => .error EISDIR
  | .link i _, x =>
    let same := match x with | .link j _ => i == j | _ => false
    if p = q ∨ same = true then .ok s
    else
      let s1 := dropAt s q x
      done { s1 with links := (q, i) :: s1.links.filter fun e => !(e.1 == p) }
  | .file i further, x =>
    let same := match x with | .file j _ => i == j | _ => false
    if p = q ∨ same = true then .ok s
    else
      let s1 := dropAt s q x
      if further then done { s1 with names := (q, i) :: s1.names.filter fun e => !(e.1 == p) }
      else done { s1 with base := { s1.base with files := s1.base.files.set i { (s1.base.files.getD i ⟨[], [], false⟩) with path := q } } }

def renameAt (m : Mem) (s : State) (ofd opath on nfd npath nn : Nat) : Except Nat State :=
  match locate m s ofd opath on (fun _ => false), locate m s nfd npath nn (fun _ => false) with
  | .error e, _ => .error e
  | _, .error e => .error e
  | .ok p, .ok q =>
    if p.path = [] ∨ q.path = [] then .error EBUSY else
    match look s p.path with
    | .none => .error ENOENT
    | .dir => if onFile s q then .error ENOTDIR else rename s p.path q.path
    | _ =>
      -- only a directory can have or take a name that ends with a slash
      if below q.path p.path then .error ENOTEMPTY
      else if p.slash || q.slash then .error ENOTDIR
      else rename s p.path q.path

/-- `path_link`: a further name for a file or a symbolic link.  A link in the last place is
    followed only when a slash comes after it; the flag that asks for more is refused. -/
def linkAt (m : Mem) (s : State) (ofd flags opath on nfd npath nn : Nat) : Except Nat State :=
  if flags.testBit 0 then .error EINVAL else
  match locate m s ofd opath on id with
  | .error e => .error e
  | .ok p =>
    if onFile s p then .error ENOTDIR else
    if p.slash && (look s p.path matches .none) then .error ENOENT else
    match locate m s nfd npath nn (fun _ => false) with
    | .error e => .error e
    | .ok q =>
      match look s p.path, look s q.path with
      | .none, _ => .error ENOENT
      | _, .file .. | _, .link .. | _, .dir _ => .error EEXIST
      | x, .none =>
        if q.slash then .error ENOENT else
        match x with
        | .link i _ =>
          .ok (touchParent (setTimes { s with links := (q.path, i) :: s.links } (.link i) { timesOf s (.link i) with c := now s }) q.path)
        | .file i _ =>
          .ok (touchParent (setTimes { s with names := (q.path, i) :: s.names } (.file i) { timesOf s (.file i) with c := now s }) q.path)
        | _ => .error EPERM

/-- `path_symlink`: the target is any relative path; it need not exist -/
def symlinkAt (m : Mem) (s : State) (target tn dirfd path n : Nat) : Except Nat State :=
  let t := bytesAt m target tn
  if tn = 0 then .error ENOENT
  else if t.head? = some 47 then .error EPERM
  else if t.contains 0 then .error EINVAL
  else
    match locate m s dirfd path n (fun _ => false) with
    | .error e => .error e
    | .ok l =>
      match look s l.path with
      | .none =>
        if l.slash then .error ENOENT
        else
          let i := s.targets.length
          .ok (touchParent (born { s with links := (l.path, i) :: s.links, targets := s.targets ++ [t] } (.link i)) l.path)
      | _ => .error EEXIST

def readlinkAt (m : Mem) (s : State) (dirfd path n : Nat) : Except Nat (List UInt8 × State) :=
  match locate m s dirfd path n id with
  | .error e => .error e
  | .ok l =>
    if onFile s l then .error ENOTDIR else
    match look s l.path with
    | .none => .error ENOENT
    | .link _ t => .ok (t, s)
    | _ => .error EINVAL

/-! ### times -/

/-- the times after `fd_filestat_set_times` and `path_filestat_set_times`: bits 0 and 2 of
    `flags` set the time of access and of modification to the argument, bits 1 and 3 to now -/
def newTimes (s : State) (n : Node) (a m flags : Nat) : Except Nat State :=
  let t := timesOf s n
  .ok (setTimes s n
    { a := if flags.testBit 0 then a else if flags.testBit 1 then now s else t.a
      m := if flags.testBit 2 then m else if flags.testBit 3 then now s else t.m
      c := now s })

/-- a time is asked to be both the argument and now -/
def bothTimes (flags : Nat) : Bool := (flags.testBit 0 && flags.testBit 1) || (flags.testBit 2 && flags.testBit 3)

def fdSetTimes (s : State) (fd a m flags : Nat) : Except Nat State :=
  if bothTimes flags then .error EINVAL else
  match getFd s.base fd with
  | some d =>
    match d.kind with
    | .file i => newTimes s (.file i) a m flags
    | .dir p => newTimes s (.dir p) a m flags
    | _ => .error EBADF
  | none => .error EBADF

def pathSetTimes (mem : Mem) (s : State) (dirfd flags path n a m fst : Nat) : Except Nat State :=
  if bothTimes fst then .error EINVAL else
  match locate mem s dirfd path n (flags.testBit 0 || ·) with
  | .error e => .error e
  | .ok l =>
    if onFile s l then .error ENOTDIR else
    match look s l.path with
    | .none => .error ENOENT
    | .file i _ => newTimes s (.file i) a m fst
    | .link i _ => newTimes s (.link i) a m fst
    | .dir => newTimes s (.dir l.path) a m fst

/-! ### directories -/

/-- the entries of directory `d`: `.` and `..` first, then the files and directories in the
    order of `Wasi.entries`, further names, links -/
def dirList (s : State) (d : Path) : List (List UInt8 × Nat × Nat) :=
  [([46], 3, 0), ([46, 46], 3, 0)] ++ entries s.base d ++
  ((s.names.filter fun e => e.1.dropLast == d).map fun e => (e.1.getLastD [], 4, fileInode e.2)) ++
  ((s.links.filter fun e => e.1.dropLast == d).map fun e => (e.1.getLastD [], 7, linkInode e.2))

def readdir (s : State) (fd cookie : Nat) : Except Nat (List UInt8 × State) :=
  match getFd s.base fd with
  | some d =>
    match d.kind with
    | .dir p => .ok (dirents cookie ((dirList s p).drop cookie), s)
    | _ => .error ENOTDIR
  | none => .error EBADF

/-! ### `poll_oneoff` -/

/-- a subscription (48 bytes): what the event gives back, its kind (0 clock, 1 read,
    2 write), the clock or descriptor, the time, whether that is a point in time -/
structure Sub where
  user : List UInt8
  tag : Nat
  id : Nat
  timeout : Nat
  absolute : Bool

def subAt (m : Mem) (a : Nat) : Sub :=
  ⟨bytesAt m a 8, (m.byte (a + 8)).toNat, m.readN (a + 16) 4, m.readN (a + 24) 8, (m.byte (a + 40)).toNat.testBit 0⟩

/-- an event (32 bytes) -/
def event (x : Sub) (errno nbytes flags : Nat) : List UInt8 :=
  x.user ++ le 2 errno ++ le 1 x.tag ++ List.replicate 5 0 ++ le 8 nbytes ++ le 2 flags ++ List.replicate 6 0

/-- What a subscription to a descriptor answers at once.  Nothing in the model blocks: all of
    the input is there from the start, and files and the output streams take every write. -/
def fdEvent (b : Wasi.State) (x : Sub) : List UInt8 :=
  match getFd b x.id with
  | none => event x EBADF 0 0
  | some d =>
    match d.kind, x.tag with
    | .stdin, 1 => event x ESUCCESS b.stdin.length 0
    | .stdout, 2 | .stderr, 2 => event x ESUCCESS 0 0
    | .file i, 1 =>
      let left := (b.files.getD i ⟨[], [], false⟩).data.length - d.pos
      event x ESUCCESS left (if left = 0 then 1 else 0)
    | .file _, 2 => event x ESUCCESS 0 0
    | _, _ => event x EBADF 0 0

/-- when the clock subscription `x` is due -/
def due (t : Nat) (x : Sub) : Nat := if x.absolute then x.timeout else t + x.timeout

/-- `poll_oneoff`: the events that are ready.  If there are none, the clock moves on to the
    first time that is due.  `none`: a kind or a clock outside the standard. -/
def poll (b : Wasi.State) (xs : List Sub) : Option (List (List UInt8) × Nat) :=
  if xs.any fun x => decide (x.tag > 2) || (x.tag == 0 && decide (x.id > 3)) then none else
  let clocks := xs.filter fun x => x.tag == 0
  let t := if xs.any fun x => x.tag != 0 then b.clock
    else match clocks.map (due b.clock) with
      | [] => b.clock
      | d :: ds => max b.clock (ds.foldl min d)
  some (xs.filterMap fun x =>
    if x.tag = 0 then (if due b.clock x ≤ t then some (event x ESUCCESS 0 0) else none)
    else some (fdEvent b x), t)

/-! ### the functions and their dispatch -/

/-- the functions of preview 1 that `Wasi.Fn` lacks -/
inductive Ext
  | fdFdstatSetRights | fdFilestatSetTimes | pathFilestatSetTimes | pathLink | pathReadlink | pathSymlink
  | pollOneoff | procRaise | sockAccept | sockRecv | sockSend | sockShutdown
  deriving DecidableEq, Repr

/-- the 46 functions of preview 1 -/
inductive Fn
  | base (f : Wasi.Fn)
  | ext (f : Ext)
  deriving DecidableEq, Repr

def Ext.names : List (String × Ext) :=
  [("fd_fdstat_set_rights", .fdFdstatSetRights), ("fd_filestat_set_times", .fdFilestatSetTimes),
   ("path_filestat_set_times", .pathFilestatSetTimes), ("path_link", .pathLink), ("path_readlink", .pathReadlink),
   ("path_symlink", .pathSymlink), ("poll_oneoff", .pollOneoff), ("proc_raise", .procRaise), ("sock_accept", .sockAccept),
   ("sock_recv", .sockRecv), ("sock_send", .sockSend), ("sock_shutdown", .sockShutdown)]

/-- the same table with the names as bytes, for the kernel (see `Wasi.Fn.table`) -/
def Ext.table : List (List Nat × Ext) :=
  [([102, 100, 95, 102, 100, 115, 116, 97, 116, 95, 115, 101, 116, 95, 114, 105, 103, 104, 116, 115], .fdFdstatSetRights),
   ([102, 100, 95, 102, 105, 108, 101, 115, 116, 97, 116, 95, 115, 101, 116, 95, 116, 105, 109, 101, 115], .fdFilestatSetTimes),
   ([112, 97, 116, 104, 95, 102, 105, 108, 101, 115, 116, 97, 116, 95, 115, 101, 116, 95, 116, 105, 109, 101, 115], .pathFilestatSetTimes),
   ([112, 97, 116, 104, 95, 108, 105, 110, 107], .pathLink),
   ([112, 97, 116, 104, 95, 114, 101, 97, 100, 108, 105, 110, 107], .pathReadlink),
   ([112, 97, 116, 104, 95, 115, 121, 109, 108, 105, 110, 107], .pathSymlink),
   ([112, 111, 108, 108, 95, 111, 110, 101, 111, 102, 102], .pollOneoff),
   ([112, 114, 111, 99, 95, 114, 97, 105, 115, 101], .procRaise),
   ([115, 111, 99, 107, 95, 97, 99, 99, 101, 112, 116], .sockAccept),
   ([115, 111, 99, 107, 95, 114, 101, 99, 118], .sockRecv),
   ([115, 111, 99, 107, 95, 115, 101, 110, 100], .sockSend),
   ([115, 111, 99, 107, 95, 115, 104, 117, 116, 100, 111, 119, 110], .sockShutdown)]

#guard Ext.table == Ext.names.map (fun p => (strBytes p.1, p.2))
#guard Wasi.Fn.names.length + Ext.names.length == 46

def Fn.ofImport (i : Import) : Option Fn :=
  match Wasi.Fn.ofImport i with
  | some f => some (.base f)
  | none => if i.module = moduleName then (Ext.table.find? fun p => p.1 = i.name).map fun p => .ext p.2 else none

/-- the function that import `f` of `m` stands for -/
def fnOf (m : Module) (f : Nat) : Option Fn := ((funcImports m)[f]?).bind Fn.ofImport

/-- what a call reads and where it may write (see `Wasi.access`) -/
def extAccess (f : Ext) (args : List Value) : Option Access :=
  match f, args with
  | .fdFdstatSetRights, [.i32 _, .i64 _, .i64 _] => some {}
  | .fdFilestatSetTimes, [.i32 _, .i64 _, .i64 _, .i32 _] => some {}
  | .pathFilestatSetTimes, [.i32 _, .i32 _, .i32 path, .i32 n, .i64 _, .i64 _, .i32 _] => some { reads := [(path.toNat, n.toNat)] }
  | .pathLink, [.i32 _, .i32 _, .i32 op, .i32 on, .i32 _, .i32 np, .i32 nn] =>
    some { reads := [(op.toNat, on.toNat), (np.toNat, nn.toNat)] }
  | .pathReadlink, [.i32 _, .i32 path, .i32 n, .i32 buf, .i32 len, .i32 used] =>
    some { reads := [(path.toNat, n.toNat)], writes := [(buf.toNat, len.toNat), (used.toNat, 4)] }
  | .pathSymlink, [.i32 op, .i32 on, .i32 _, .i32 np, .i32 nn] =>
    some { reads := [(op.toNat, on.toNat), (np.toNat, nn.toNat)] }
  | .pollOneoff, [.i32 subs, .i32 events, .i32 n, .i32 ne] =>
    some { reads := [(subs.toNat, 48 * n.toNat)], writes := [(events.toNat, 32 * n.toNat), (ne.toNat, 4)] }
  | .procRaise, [.i32 _] => some {}
  | .sockAccept, [.i32 _, .i32 _, .i32 _] => some {}
  | .sockRecv, [.i32 _, .i32 _, .i32 _, .i32 _, .i32 _, .i32 _] => some {}
  | .sockSend, [.i32 _, .i32 _, .i32 _, .i32 _, .i32 _] => some {}
  | .sockShutdown, [.i32 _, .i32 _] => some {}
  | _, _ => none

def access (f : Fn) (args : List Value) (m : Mem) (s : State) : Option Access :=
  match f with
  | .base f => Wasi.access f args m s.base
  | .ext f => extAccess f args

/-- the outcome of a call (see `Wasi.Out`) -/
structure Out where
  errno : Nat
  writes : List Write
  st : State
  refused : Bool := false

def fail (s : State) (e : Nat) : Out := ⟨e, [], s, false⟩

/-- a call that gives back a new state only -/
def done (s : State) : Except Nat State → Out
  | .ok s' => ⟨ESUCCESS, [], s', false⟩
  | .error e => fail s e

/-- a call that writes a value at `p`, as `enc` lays it out -/
def put {α : Type} (enc : α → List UInt8) (s : State) (p : Nat) : Except Nat (α × State) → Out
  | .ok (x, s') => ⟨ESUCCESS, [(p, enc x)], s', false⟩
  | .error e => fail s e

/-- a call that fills a buffer of `len` bytes and writes the number of bytes at `used` -/
def fill (s : State) (buf len used : Nat) : Except Nat (List UInt8 × State) → Out
  | .ok (bs, s') => ⟨ESUCCESS, [(buf, bs.take len), (used, le 4 (bs.take len).length)], s', false⟩
  | .error e => fail s e

/-- a call on a descriptor that ends in `e` when it is open -/
def onFd (s : State) (fd e : Nat) : Out :=
  match getFd s.base fd with
  | some _ => fail s e
  | none => fail s EBADF

def pollOneoff (m : Mem) (s : State) (subs events n ne : Nat) : Out :=
  if n = 0 then fail s EINVAL else
  match poll s.base ((List.range n).map fun i => subAt m (subs + 48 * i)) with
  | none => ⟨EINVAL, [], s, true⟩
  | some (evs, t) =>
    ⟨ESUCCESS, [(events, evs.flatten.take (32 * n)), (ne, le 4 evs.length)], { s with base := { s.base with clock := t } }, false⟩

/-- the 12 functions that `Wasi` lacks -/
def extCall (rich : Bool) (f : Ext) (args : List Value) (m : Mem) (s : State) : Option Out :=
  match f, args with
  -- as wasmtime: rights cannot be given up
  | .fdFdstatSetRights, [.i32 fd, .i64 _, .i64 _] => some (onFd s fd.toNat ENOTSUP)
  | .fdFilestatSetTimes, [.i32 fd, .i64 a, .i64 t, .i32 fl] =>
    some (if fl.toNat > 15 then ⟨EINVAL, [], s, true⟩
      else if rich then done s (fdSetTimes s fd.toNat a.toNat t.toNat fl.toNat) else onFd s fd.toNat ENOTSUP)
  | .pathFilestatSetTimes, [.i32 fd, .i32 lf, .i32 path, .i32 n, .i64 a, .i64 t, .i32 fl] =>
    some (if fl.toNat > 15 then ⟨EINVAL, [], s, true⟩
      else if rich then done s (pathSetTimes m s fd.toNat lf.toNat path.toNat n.toNat a.toNat t.toNat fl.toNat)
      else onFd s fd.toNat ENOTSUP)
  | .pathLink, [.i32 ofd, .i32 lf, .i32 op, .i32 on, .i32 nfd, .i32 np, .i32 nn] =>
    some (if rich then done s (linkAt m s ofd.toNat lf.toNat op.toNat on.toNat nfd.toNat np.toNat nn.toNat)
      else onFd s ofd.toNat ENOTSUP)
  | .pathReadlink, [.i32 fd, .i32 path, .i32 n, .i32 buf, .i32 len, .i32 used] =>
    some (if rich then fill s buf.toNat len.toNat used.toNat (readlinkAt m s fd.toNat path.toNat n.toNat)
      else onFd s fd.toNat ENOTSUP)
  | .pathSymlink, [.i32 op, .i32 on, .i32 fd, .i32 np, .i32 nn] =>
    some (if rich then done s (symlinkAt m s op.toNat on.toNat fd.toNat np.toNat nn.toNat) else onFd s fd.toNat ENOTSUP)
  | .pollOneoff, [.i32 subs, .i32 events, .i32 n, .i32 ne] => some (pollOneoff m s subs.toNat events.toNat n.toNat ne.toNat)
  -- as wasmtime: a program cannot send itself a signal
  | .procRaise, [.i32 _] => some (fail s ENOTSUP)
  | .sockAccept, [.i32 fd, .i32 _, .i32 _] => some (onFd s fd.toNat ENOTSOCK)
  | .sockRecv, [.i32 fd, .i32 _, .i32 _, .i32 _, .i32 _, .i32 _] => some (onFd s fd.toNat ENOTSOCK)
  | .sockSend, [.i32 fd, .i32 _, .i32 _, .i32 _, .i32 _] => some (onFd s fd.toNat ENOTSOCK)
  | .sockShutdown, [.i32 fd, .i32 _] => some (onFd s fd.toNat ENOTSOCK)
  | _, _ => none

/-- the answer of `Wasi`, around whatever else is in the state -/
def lift (s : State) (o : Wasi.Out) : Out := ⟨o.errno, o.writes, { s with base := o.st }, o.refused⟩

/-- descriptor `fd` is a file that was not opened to be read (written) -/
def closedTo (s : State) (fd : Nat) (writing : Bool) : Bool :=
  match getFd s.base fd with
  | some ⟨.file _, _, _, _⟩ => if writing then !(modeOf s fd).write else !(modeOf s fd).read
  | _ => false

/-- the file of descriptor `fd` was written -/
def wrote (s : State) (fd : Nat) : State :=
  match getFd s.base fd with
  | some ⟨.file i, _, _, _⟩ => touch s (.file i)
  | _ => s

/-- why a call of the first group is refused before `Wasi` sees it: the descriptor was not
    opened for it -/
def refusal (f : Wasi.Fn) (args : List Value) (s : State) : Option Nat :=
  match f, args with
  | .fdRead, .i32 fd :: _ | .fdPread, .i32 fd :: _ => if closedTo s fd.toNat false then some EBADF else none
  | .fdWrite, .i32 fd :: _ | .fdPwrite, .i32 fd :: _ | .fdAllocate, .i32 fd :: _ => if closedTo s fd.toNat true then some EBADF else none
  | .fdFilestatSetSize, .i32 fd :: _ => if closedTo s fd.toNat true then some EINVAL else none
  | _, _ => none

/-- what a successful call of the first group changes outside the state of `Wasi`: the time
    of a file that was written, and which descriptors are open -/
def after (f : Wasi.Fn) (args : List Value) (s : State) : State :=
  match f, args with
  | .fdWrite, .i32 fd :: _ | .fdPwrite, .i32 fd :: _ | .fdAllocate, .i32 fd :: _ | .fdFilestatSetSize, .i32 fd :: _ => wrote s fd.toNat
  | .fdClose, .i32 fd :: _ => dropMode s fd.toNat
  | .fdRenumber, .i32 a :: .i32 b :: _ =>
    if a = b then s else setMode (dropMode s a.toNat) b.toNat (modeOf s a.toNat)
  | .fdFdstatSetFlags, .i32 fd :: .i32 fl :: _ => setMode s fd.toNat { modeOf s fd.toNat with flags := fl.toNat }
  | _, _ => s

/-- a call that `Wasi` answers -/
def viaBase (f : Wasi.Fn) (args : List Value) (s : State) (o : Wasi.Out) : Out :=
  match refusal f args s with
  | some e => fail s e
  | none =>
    let r := lift s o
    if o.errno = ESUCCESS then { r with st := after f args r.st } else r

/-- the functions of the first group that see links, times and access modes themselves;
    `none`: any other, and arguments that do not have the types of the standard -/
def own (f : Wasi.Fn) (args : List Value) (m : Mem) (s : State) : Option Out :=
  match f, args with
  | .fdFdstatGet, [.i32 fd, .i32 p] => some (put FdStat.bytes s p.toNat (fdFdstat s fd.toNat))
  | .fdFilestatGet, [.i32 fd, .i32 p] => some (put Stat.bytes s p.toNat (fdStat s fd.toNat))
  | .fdReaddir, [.i32 fd, .i32 buf, .i32 len, .i64 ck, .i32 used] =>
    some (fill s buf.toNat len.toNat used.toNat (readdir s fd.toNat ck.toNat))
  | .pathFilestatGet, [.i32 fd, .i32 lf, .i32 path, .i32 n, .i32 p] =>
    some (put Stat.bytes s p.toNat (pathStat m s fd.toNat lf.toNat path.toNat n.toNat))
  | .pathOpen, [.i32 fd, .i32 lf, .i32 path, .i32 n, .i32 ofl, .i64 r, .i64 _, .i32 fl, .i32 p] =>
    some (put (le 4) s p.toNat (openAt m s fd.toNat lf.toNat path.toNat n.toNat ofl.toNat r.toNat fl.toNat))
  | .pathCreateDirectory, [.i32 fd, .i32 path, .i32 n] => some (done s (mkdirAt m s fd.toNat path.toNat n.toNat))
  | .pathRemoveDirectory, [.i32 fd, .i32 path, .i32 n] => some (done s (rmdirAt m s fd.toNat path.toNat n.toNat))
  | .pathUnlinkFile, [.i32 fd, .i32 path, .i32 n] => some (done s (unlinkAt m s fd.toNat path.toNat n.toNat))
  | .pathRename, [.i32 ofd, .i32 op, .i32 on, .i32 nfd, .i32 np, .i32 nn] =>
    some (done s (renameAt m s ofd.toNat op.toNat on.toNat nfd.toNat np.toNat nn.toNat))
  | _, _ => none

/-- the functions of the first group where links, times and access modes exist -/
def richCall (f : Wasi.Fn) (args : List Value) (m : Mem) (s : State) : Option Out :=
  match own f args m s with
  | some o => some o
  | none => (Wasi.call f args m s.base).map (viaBase f args s)

/-- a call of any function but `proc_exit` -/
def call (rich : Bool) (f : Fn) (args : List Value) (m : Mem) (s : State) : Option Out :=
  match f with
  | .base f => if rich then richCall f args m s else (Wasi.call f args m s.base).map (lift s)
  | .ext f => extCall rich f args m s

/-- the answer of a host, with its state inside a larger one -/
def mapH {σ τ : Type} (φ : σ → τ) : HRes σ → HRes τ
  | .ok vals m g hs => .ok vals m g (φ hs)
  | .trap m g hs => .trap m g (φ hs)
  | .exit c m g hs => .exit c m g (φ hs)
  | .oof => .oof
  | .invalid => .invalid
  | .unsupported => .unsupported

/-- one call, as the semantics sees it: the three steps of `Wasi.hcall` -/
def hcall (rich strict : Bool) (f : Fn) (args : List Value) (mem : Mem) (globals : List Value) (s : State) : HRes State :=
  if f = .base .procExit then mapH (fun _ => s) (procExit args mem globals s.base)
  else
    match access f args mem s with
    | none => .invalid
    | some a =>
      if a.ok mem then
        match call rich f args mem s with
        | none => .invalid
        | some o =>
          if o.writes.all (covered a) then
            if strict && o.refused then .trap mem globals s
            else .ok [.i32 (BitVec.ofNat 32 o.errno)] (applyWrites mem o.writes) globals o.st
          else .invalid       -- never: `call_covered` in Wasm2Lean.SoundnessWasiFull
      else if strict then .trap mem globals s
      else .ok [.i32 (BitVec.ofNat 32 EFAULT)] mem globals { s with base := { s.base with faults := s.base.faults + 1 } }

/-- **The host of module `m`, with every function of preview 1.** -/
def host (m : Module) (nan : NanChoice) (strict : Bool := false) (rich : Bool := true) : Host State :=
  { call := fun f args mem globals s =>
      match fnOf m f with
      | some fn => hcall rich strict fn args mem globals s
      | none => .unsupported
    nan := nan
    indirect := none }

/-! ### what every call keeps -/

/-- where a call may write -/
def writeRanges (f : Fn) (args : List Value) (mem : Mem) (s : State) : List Range :=
  match access f args mem s with
  | some a => a.writes
  | none => []

/-- **The contract of every call** (the statement of `Wasi.hcall_contract`, for the 46 functions
    and for both settings of `rich`).  When a call returns, the globals, the size of the memory
    and its page limit are unchanged, there is one result, and every byte outside the declared
    ranges is unchanged; when a declared range is not inside the memory, no byte changes.
    Only `proc_exit` exits, only a strict host traps, and both leave memory, globals and the
    state of the host as they were. -/
theorem hcall_contract (rich strict : Bool) (f : Fn) (args : List Value) (mem : Mem) (globals : List Value) (s : State) :
    match hcall rich strict f args mem globals s with
    | .ok vals mem' globals' _ =>
      globals' = globals ∧ mem'.size = mem.size ∧ mem'.maxPages = mem.maxPages ∧ f ≠ .base .procExit ∧ vals.length = 1 ∧
      (∀ j, outside (writeRanges f args mem s) j → mem'.byte j = mem.byte j) ∧
      (∀ a, access f args mem s = some a → a.ok mem = false → mem' = mem)
    | .exit _ mem' globals' s' => f = .base .procExit ∧ mem' = mem ∧ globals' = globals ∧ s' = s
    | .trap mem' globals' s' => strict = true ∧ mem' = mem ∧ globals' = globals ∧ s' = s
    | _ => True := by
  unfold hcall
  by_cases h : f = .base .procExit
  · rw [ite_eq_left h]
    rcases procExit_cases args mem globals s.base with ⟨c, hc⟩ | hc <;> rw [hc]
    · exact (show f = .base .procExit ∧ mem = mem ∧ globals = globals ∧ s = s from ⟨h, rfl, rfl, rfl⟩)
    · exact True.intro
  · rw [ite_eq_right h]
    cases ha : access f args mem s with
    | none => trivial
    | some a =>
      simp only []
      by_cases hok : a.ok mem = true
      · rw [ite_eq_left hok]
        cases call rich f args mem s with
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

/-! ### the first model inside this one -/

/-- **Without links and times, a call of the first group is the call of `Wasi`**: the same
    outcome, results, memory and globals, and the same state apart from what this file adds,
    which stays as it is. -/
theorem hcall_base (strict : Bool) (f : Wasi.Fn) (args : List Value) (mem : Mem) (globals : List Value) (s : State) :
    hcall false strict (.base f) args mem globals s =
      mapH (fun b => { s with base := b }) (Wasi.hcall strict f args mem globals s.base) := by
  unfold hcall Wasi.hcall
  by_cases h : f = .procExit
  · subst h
    simp only [ite_true]
    rcases procExit_cases args mem globals s.base with ⟨c, hc⟩ | hc <;> rw [hc] <;> rfl
  · have h' : ¬ Fn.base f = .base .procExit := fun e => h (Fn.base.inj e)
    rw [ite_eq_right h, ite_eq_right h']
    simp only [access, call]
    cases Wasi.access f args mem s.base with
    | none => rfl
    | some a =>
      simp only []
      by_cases hok : a.ok mem = true
      · rw [ite_eq_left hok, ite_eq_left hok]
        cases Wasi.call f args mem s.base with
        | none => rfl
        | some o =>
          simp only [Bool.false_eq_true, ite_false, Option.map_some, lift]
          by_cases hc : o.writes.all (covered a) = true
          · rw [ite_eq_left hc, ite_eq_left hc]
            by_cases hs : (strict && o.refused) = true
            · rw [ite_eq_left hs, ite_eq_left hs]; rfl
            · rw [ite_eq_right hs, ite_eq_right hs]; rfl
          · rw [ite_eq_right hc, ite_eq_right hc]; rfl
      · rw [ite_eq_right hok, ite_eq_right hok]
        cases strict <;> rfl

end WasiFull
end Wasm2Lean
