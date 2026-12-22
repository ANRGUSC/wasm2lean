import Wasm2Lean.Decode
import Wasm2Lean.Slice
import Wasm2Lean.Tactics

/- A framing judgment and a projection of the index spaces used by this one
   component. This is a structural check. It does not model ABI execution. -/
namespace VesperRoute
open Wasm2Lean Wasm2Lean.Decode

structure Chunk where
  tag : Nat
  sizeBytes : List Nat
  file : File

def Chunk.wire (c : Chunk) := c.tag :: (c.sizeBytes ++ c.file.bytes)

def Chunk.valid (c : Chunk) : Bool :=
  c.tag ≤ 11 && whole u32 c.sizeBytes == some c.file.len

def code (cs : List Chunk) := cs.flatMap Chunk.wire
def cores (cs : List Chunk) := (cs.filter (·.tag == 1)).map Chunk.file
def header := [0,97,115,109,13,0,1,0]

/-- Split a component body into well-sized sections. Collect the *payloads*
of all and only the top-level module sections in wire order. -/
inductive Frames : List Nat → List (List Nat) → Prop
  | done : Frames [] []
  | next {id : Nat} {size body tail : List Nat} {mods : List (List Nat)}
      (tag : id ≤ 11) (len : whole u32 size = some body.length) (rest : Frames tail mods) :
      Frames (id :: (size ++ body ++ tail)) (if id = 1 then body :: mods else mods)

theorem frames {cs : List Chunk} (h : cs.all Chunk.valid = true) :
    Frames (code cs) ((cores cs).map File.bytes) := by
  induction cs with
  | nil => exact .done
  | cons c cs ih =>
    simp only [List.all_cons, Bool.and_eq_true, Chunk.valid, decide_eq_true_eq, beq_iff_eq] at h
    have len : whole u32 c.sizeBytes = some c.file.bytes.length := by
      rw [File.bytes_length]
      exact h.1.2
    have step := Frames.next h.1.1 len (ih h.2)
    by_cases he : c.tag = 1 <;>
      simpa [code, cores, Chunk.wire, he] using step

def ascii (s : String) := s.toList.map (fun c => c.toNat)
def checkName := ascii "vesper:certificate/kernel@0.1.0#check"
def iface := ascii "vesper:certificate/kernel@0.1.0"

/-- The module in each core instance, or none for synthetic export records. -/
def coreInstance (bs : List Nat) : Option (Option Nat × List Nat) := do
  match bs with
  | 0 :: r =>
    let (m, r) ← u32 r
    let (_, r) ← vec (fun xs => (do
      let (_, 18 :: xs) ← bytesVec xs | none
      u32 xs : Option (Nat × List Nat))) r
    return (some m, r)
  | 1 :: r =>
    let (_, r) ← vec «export» r
    return (none, r)
  | _ => none

structure Spaces where
  inst : List (Option Nat) := []
  funcs : Nat := 0
  mems : Nat := 0
  cfuncs : Nat := 0
  imports : Nat := 0
  alloc : Bool := false
  memory : Bool := false

inductive Alias where
  | core (sort inst : Nat) (nm : List Nat)
  | comp (sort : Nat)

def readAlias (bs : List Nat) : Option (Alias × List Nat) := do
  match bs with
  | 0 :: k :: 1 :: r =>
    let (i, r) ← u32 r
    let (n, r) ← bytesVec r
    return (.core k i n, r)
  | k :: 0 :: r =>
    let (_, r) ← u32 r
    let (_, r) ← bytesVec r
    return (.comp k, r)
  | _ => none

def aliasStep (s : Spaces) (a : Alias) : Option Spaces :=
  match a with
  | .core 0 i n => some { s with
      funcs := s.funcs + 1
      alloc := s.alloc || (s.funcs == 57 && i == 2 && n == ascii "cabi_realloc") }
  | .core 2 i n => some { s with
      mems := s.mems + 1
      memory := s.memory || (s.mems == 0 && i == 2 && n == ascii "memory") }
  | .comp 1 => some { s with cfuncs := s.cfuncs + 1 }
  | .comp 3 => some s
  | _ => none

/-- Project only the declarations that change the indices used by check.
We rely on component validation for the uninspected type and option data. -/
def advance (s : Spaces) (c : Chunk) : Option Spaces := do
  match c.tag with
  | 0 | 1 | 7 => return s
  | 2 =>
    let instances ← whole (vec coreInstance) c.file.bytes
    return { s with inst := s.inst ++ instances }
  | 6 =>
    let items ← whole (vec readAlias) c.file.bytes
    items.foldlM aliasStep s
  | 8 =>
    match c.file.bytes with
    | 1 :: 1 :: 0 :: _ | 1 :: 3 :: _ => return { s with funcs := s.funcs + 1 }
    | _ => none
  | 10 =>
    let 1 :: 0 :: r := c.file.bytes | none
    let (_, 5 :: r) ← bytesVec r | none
    let _ ← whole u32 r
    return { s with imports := s.imports + 1 }
  | _ => none

/-- Instance 2 was instantiated from module 0. The next core function,
component function and component instance have indices 138, 43 and 18. -/
def prior (cs : List Chunk) : Bool :=
  match cs.foldlM advance ({} : Spaces) with
  | none => false
  | some s => s.inst[2]? == some (some 0) && s.funcs == 138 && s.cfuncs == 43 &&
      s.imports == 18 && s.alloc && s.memory

def signature (idx : Nat) :=
  [2,112,125,64,3,8] ++ ascii "manifest" ++ [idx,7] ++ ascii "receipt" ++
  [idx,4] ++ ascii "pins" ++ [idx,0,127]

/-- The forwarding component imports function 0 and re-exports it as check. -/
def forwarder := header ++ [7,32] ++ signature 0 ++
  [10,22,1,0,17] ++ ascii "import-func-check" ++ [1,1,7,32] ++ signature 2 ++
  [11,13,1,0,5] ++ ascii "check" ++ [1,0,1,1,3]

/-- Exact wire forms for the alias, canonical lift with memory 0 and realloc
57, and the forwarding instance exporting the public kernel interface. -/
def route : List (Nat × List Nat) :=
  [(7, signature 40), (6, [1,0,0,1,2,37] ++ checkName),
   (8, [1,0,0,138,1,2,3,0,4,57,41]),
   (4, forwarder), (5, [1,0,0,1,17] ++ ascii "import-func-check" ++ [1,43]),
   (11, [1,0,31] ++ iface ++ [5,18,0])]

def binding (cs : List Chunk) : Bool :=
  prior (cs.take 188) &&
  (((cs.drop 188).take 6).map fun c => (c.tag, c.file.bytes)) == route

/-- Follow section boundaries from the core header to the first export
section, and parse its entire vector using the ordinary Wasm2Lean decoder. -/
def exportsAt (f : File) (atByte : Nat) : Nat → Option (List Export)
  | 0 => none
  | n+1 => do
    guard (atByte + 6 ≤ f.len)
    let id :: head := f.slx atByte (atByte+6) [] | none
    let (len, unused) ← u32 head
    let start := atByte + 6 - unused.length
    guard (start + len ≤ f.len)
    if id = 7 then whole (vec «export») (f.slx start (start + len) [])
    else exportsAt f (start + len) n

def coreBinding (f : File) : Bool :=
  f.slx 0 8 [] == [0,97,115,109,1,0,0,0] &&
  match exportsAt f 8 7 with
  | none => false
  | some xs =>
    xs.find? (·.name == checkName) == some ⟨checkName, 0, 1920⟩ &&
    xs.find? (·.name == ascii "cabi_realloc") == some ⟨ascii "cabi_realloc", 0, 1919⟩ &&
    xs.find? (·.name == ascii "memory") == some ⟨ascii "memory", 2, 0⟩
end VesperRoute
