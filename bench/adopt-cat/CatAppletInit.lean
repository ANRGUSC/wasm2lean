/- Small callees on the cat applet's no-options path. The copied OsString
   TypeId, stdin buffer initialization and __isatty result are derived
   directly from guest execution and the Preview 1 model. -/
import Coreutils
import Showcase.WasiCatArguments
import Showcase.WasiFrameWrites

open Wasm2Lean Wasm2Lean.Wasi Coreutils
namespace CatAppletInit
set_option linter.all false
set_option maxRecDepth 100000
set_option maxHeartbeats 800000

/-- The type-id method copies the literal halves in reverse address order. -/
def typed (m : Mem) : Mem :=
  (m.write64 982696 1601765980019928199#64).write64 982688 16768734776706384730#64

private theorem type_id_entry {σ : Type} (host : Host σ) (fuel : Nat)
    (m : Mem) (w : World σ) :
    f251 host (fuel+1) m w 982368#32 0#32 982688#32 1670920#32 =
    optK (m.load64 1060348) (fun hi =>
      optK (m.store64 982696 hi) (fun m' =>
        optK (m'.load64 1060340) (fun lo =>
          optK (m'.store64 982688 lo) (fun m'' =>
            .ok [] ⟨m'', [.i32 982368#32, .i32 0#32], w⟩)
            (.trap ⟨m', [.i32 982368#32, .i32 0#32], w⟩))
          (.trap ⟨m', [.i32 982368#32, .i32 0#32], w⟩))
        (.trap ⟨m, [.i32 982368#32, .i32 0#32], w⟩))
      (.trap ⟨m, [.i32 982368#32, .i32 0#32], w⟩) := by
  kernel_exact (invoke_succ_at host fuel Coreutils.module 251 [.i32 982688#32, .i32 1670920#32]
    ⟨m, [.i32 982368#32, .i32 0#32], w⟩ ⟨0, [], f251.c0⟩
    213 24 funcs.tl22 (by kernel_rfl) funcs.at22 (by kernel_rfl) (by kernel_rfl))

theorem downcast_type (strict : Bool) (nan : NanChoice) (fuel : Nat)
    (m : Mem) (w : World State)
    (hi : m.load64 1060348 = some 1601765980019928199#64)
    (lo : m.load64 1060340 = some 16768734776706384730#64) :
    callIndirectFn (mkEnv Coreutils.module (Wasi.host Coreutils.module nan strict) (fuel+1))
      0 ⟨[.i32, .i32], []⟩ 108#32 [.i32 982688#32, .i32 1670920#32]
      ⟨m, [.i32 982368#32, .i32 0#32], w⟩ =
      .ok [] ⟨typed m, [.i32 982368#32, .i32 0#32], w⟩ := by
  have slot : tableLookup Coreutils.module.elems 108 = some 251 := by
    rw [tableLookup_eq]
    kernel_rfl
  have table : Coreutils.module.staticTable = true := by kernel_rfl
  have ft : Coreutils.module.funcType 251 = some ⟨[.i32, .i32], []⟩ := by kernel_rfl
  have imports : Coreutils.module.nImportedFuncs = 14 := by kernel_rfl
  have defined : ¬ 251 < Coreutils.module.nImportedFuncs := by rw [imports]; decide
  have fit := (Mem.load64_eq_some_iff.mp hi).1
  let u := m.write64 982696 1601765980019928199#64
  have next : u.load64 1060340 = some 16768734776706384730#64 := by
    rw [Mem.load64_eq_some (by simp only [u, Mem.size_write64]; omega)]
    rw [show u.read64 1060340 = m.read64 1060340 from Mem.read64_write64_disjoint (by decide)]
    rw [(Mem.load64_eq_some_iff.mp lo).2]
  have s1 : m.store64 982696 1601765980019928199#64 = some u :=
    Mem.store64_eq_some (by omega)
  have s2 : u.store64 982688 16768734776706384730#64 = some (typed m) :=
    Mem.store64_eq_some (by simp only [u, Mem.size_write64]; omega)
  simp only [callIndirectFn, mkEnv, Wasi.host, table, slot, ft, callFn, defined,
    BitVec.reduceToNat, Nat.not_lt_zero, Bool.false_eq_true, not_false_eq_true,
    false_or, ↓reduceIte]
  change f251 (Wasi.host Coreutils.module nan strict) (fuel+1) m w 982368#32 0#32
    982688#32 1670920#32 = _
  simp only [type_id_entry, hi, s1, next, s2, optK]

theorem type_words (m : Mem) (hi : m.load64 1060348 = some 1601765980019928199#64) :
    (typed m).load64 982688 = some 16768734776706384730#64 ∧
    (typed m).load64 982696 = some 1601765980019928199#64 := by
  have fit := (Mem.load64_eq_some_iff.mp hi).1
  constructor
  · rw [typed, Mem.load64_eq_some (by simp only [Mem.size_write64]; omega),
      Mem.read64_write64_same (by simp only [Mem.size_write64]; omega)]
  · rw [typed, Mem.load64_eq_some (by simp only [Mem.size_write64]; omega),
      Mem.read64_write64_disjoint (by decide), Mem.read64_write64_same (by omega)]

/-- The reentrant Once state changes to 2 before malloc. A successful
    return publishes the read buffer, marks it initialized and unlocks it. -/
def initializing (m : Mem) : Mem := m.write8 1623796 2#8

def initialized (m : Mem) (ptr : BitVec 32) : Mem :=
  let a := writeBytes m 1623784 (List.replicate 8 0)
  let b := writeBytes a 1623780 (le 4 8192)
  let c := writeBytes b 1623776 (le 4 ptr.toNat)
  let d := writeBytes c 1623796 [3]
  let e := writeBytes d 1623772 [0]
  writeBytes e 1623792 [0]

theorem init_stdin {σ : Type} (host : Host σ) (fuel : Nat) (m a : Mem) (w : World σ)
    (ptr : BitVec 32) (nonzero : ptr ≠ 0#32)
    (cold : m.load8 1623796 = some 0#8)
    (alloc : f813 host fuel (initializing m) w 982368#32 0#32 8192#32 =
      .ok [.i32 ptr] ⟨a, [.i32 982368#32, .i32 0#32], w⟩)
    (fit : 1623797 ≤ a.size) :
    f45 host (fuel+1) m w 982368#32 0#32 =
      .ok [] ⟨initialized a ptr, [.i32 982368#32, .i32 0#32], w⟩ := by
  let b := writeBytes a 1623784 (List.replicate 8 0)
  let c := writeBytes b 1623780 (le 4 8192)
  let d := writeBytes c 1623776 (le 4 ptr.toNat)
  let e := writeBytes d 1623796 [3]
  let f := writeBytes e 1623772 [0]
  have s0 : m.store8 1623796 2#8 = some (initializing m) :=
    Mem.store8_eq_some (Mem.load8_eq_some_iff.mp cold).1
  have s1 : a.store64 1623784 0#64 = some b := cache_zero_matches _ _ (by omega)
  have s2 : b.store32 1623780 8192#32 = some c :=
    stored_word_matches_host _ _ _ (by simp only [b, size_writeBytes]; omega)
  have s3 : c.store32 1623776 ptr = some d :=
    stored_word_matches_host _ _ _ (by simp only [c, b, size_writeBytes]; omega)
  have s4 : d.store8 1623796 3#8 = some e :=
    byte_store_matches _ _ _ (by simp only [d, c, b, size_writeBytes]; omega)
  have s5 : e.store8 1623772 0#8 = some f :=
    byte_store_matches _ _ _ (by simp only [e, d, c, b, size_writeBytes]; omega)
  have s6 : f.store8 1623792 0#8 = some (initialized a ptr) :=
    byte_store_matches _ _ _ (by simp only [f, e, d, c, b, size_writeBytes]; omega)
  simp only [f45.eq_succ, f45.n0.eq, f45.n1.eq, f45.n3.eq, BitVec.reduceToNat,
    BitVec.reduceSetWidth, Nat.zero_add, cold, optK,
    show I32.isIdx 0#32 0 = true from by rw [I32.isIdx_eq]; decide,
    Bool.cond_true, s0, alloc, callRetK, decodeTuple, decodeVal,
    show (ptr == 0#32) = false from beq_eq_false_iff_ne.mpr nonzero,
    I32.ofBool, I32.isZero_eq, Bool.cond_false, BitVec.reduceBEq, s1, s2, s3, s4, s5, s6]

def statBytes : List UInt8 :=
  le 2 0 ++ le 2 0 ++ le 4 0 ++ le 8 allRights ++ le 8 allRights

def stat (m : Mem) : Mem := writeBytes m 982344 statBytes

def preheader (m : Mem) : Mem := writeBytes (stat m) 1623988 (le 4 59)

def stdoutTrace (start : Mem) (prior : List Event) : List Event :=
  ⟨.imp 6, [.i32 1#32, .i32 980936#32], start.pages, some [.i32 0#32]⟩ :: prior

def stdinTrace (m : Mem) (mid : List Event) : List Event :=
  ⟨.imp 6, [.i32 0#32, .i32 982344#32], m.pages, some [.i32 0#32]⟩ :: mid

def trace (start m : Mem) (prior : List Event) : List Event :=
  stdinTrace m (stdoutTrace start prior)

private theorem fdstat_entry {σ : Type} (host : Host σ) (fuel : Nat) (m : Mem) (w : World σ) :
    f774 host (fuel+1) m w 982336#32 0#32 0#32 982344#32 =
    callRetK [.i32] [.i32, .i32] (hostCall host 6 [.i32 0#32, .i32 982344#32]
      ⟨m, [.i32 982336#32, .i32 0#32], w⟩)
      (fun (r : BitVec 32 × Unit) (m' : Mem) (gs : BitVec 32 × BitVec 32 × Unit) (w' : World σ) =>
        .ok [.i32 (r.1 &&& 65535#32)] ⟨m', [.i32 gs.1, .i32 gs.2.1], w'⟩)
      (fun st => .trap st) (fun x st => .exit x st) .oof .invalid .unsupported := by
  kernel_exact (invoke_succ_at host fuel Coreutils.module 774 [.i32 0#32, .i32 982344#32]
    ⟨m, [.i32 982336#32, .i32 0#32], w⟩ ⟨4, [], f774.c0⟩
    749 11 funcs.tl69 (by kernel_rfl) funcs.at69 (by kernel_rfl) (by kernel_rfl))

private theorem fdstat (strict : Bool) (nan : NanChoice) (fuel : Nat)
    (m : Mem) (stdin : List UInt8) (mid : List Event) (fit : 1623992 ≤ m.size) :
    f774 (Wasi.host Coreutils.module nan strict) (fuel+1) m ⟨catInitial stdin, mid⟩
      982336#32 0#32 0#32 982344#32 =
    .ok [.i32 0#32] ⟨stat m, [.i32 982336#32, .i32 0#32], ⟨catInitial stdin, stdinTrace m mid⟩⟩ := by
  have imported : fnOf Coreutils.module 6 = some .fdFdstatGet := by kernel_rfl
  have ok := cat_fdstat_stdio strict stdin m [.i32 982336#32, .i32 0#32] 0#32 982344#32
    (.inl rfl) (by simp only [BitVec.reduceToNat]; omega)
  rw [fdstat_entry]
  simp only [hostCall, Wasi.host, imported, ok, hostRes, callRetK, decodeTuple, decodeVal,
    BitVec.reduceAnd]
  rfl

private theorem stat_byte (m : Mem) (fit : 1623992 ≤ m.size) :
    (stat m).load8 982344 = some 0#8 := by
  have e : (stat m).bytes.get! 982344 = 0 :=
    get_written_byte m.bytes 982344 statBytes 0
      (show 982344 + statBytes.length ≤ m.bytes.size from
        Nat.le_trans (by decide) fit) (by decide)
  rw [Mem.load8_eq, Mem.load8Impl, if_pos (by simp only [stat, size_writeBytes]; omega)]
  simp only [Mem.readLE, e]
  rfl

theorem isatty (strict : Bool) (nan : NanChoice) (fuel : Nat)
    (m : Mem) (stdin : List UInt8) (mid : List Event) (fit : 1623992 ≤ m.size) :
    f784 (Wasi.host Coreutils.module nan strict) ((fuel+1)+1) m ⟨catInitial stdin, mid⟩
      982368#32 0#32 0#32 =
    .ok [.i32 0#32] ⟨preheader m, [.i32 982368#32, .i32 0#32],
      ⟨catInitial stdin, stdinTrace (preheader m) mid⟩⟩ := by
  have store : (stat m).store32 1623988 59#32 = some (preheader m) :=
    stored_word_matches_host _ _ _ (by simp only [stat, size_writeBytes]; omega)
  have pages : (preheader m).pages = m.pages := by
    change (preheader m).size / Mem.pageSize = m.size / Mem.pageSize
    rw [preheader, size_writeBytes, stat, size_writeBytes]
  have ev : stdinTrace (preheader m) mid = stdinTrace m mid := by rw [stdinTrace, pages]; rfl
  rw [ev, f784.eq_succ, f784.n0.eq]
  simp only [BitVec.reduceSub, BitVec.reduceAdd, BitVec.reduceToNat, Nat.zero_add, Nat.reduceAdd,
    fdstat strict nan fuel m stdin mid fit, optK, callRetK, decodeTuple, decodeVal, stat_byte m fit,
    BitVec.reduceSetWidth, BitVec.reduceBNe, I32.ofBool, I32.isZero_eq, BitVec.reduceBEq,
    Bool.cond_true, Bool.cond_false, f784.n1.eq, store, f784.n2.eq]

/-- The allocation address is arbitrary. The cache starts empty at
    exactly the 8192-byte capacity requested by the guest. Neither the
    fdstat buffer nor errno overlaps any byte of the stdin record. -/
theorem ready_words (a : Mem) (ptr : BitVec 32) (fit : 1623992 ≤ a.size) :
    let m := preheader (initialized a ptr)
    1623792 ≤ m.size ∧ m.load8 1623772 = some 0#8 ∧
    m.load32 1623780 = some 8192#32 ∧ m.load32 1623784 = some 0#32 ∧
    m.load32 1623788 = some 0#32 := by
  dsimp only [preheader, stat, initialized]
  refine ⟨by simp only [size_writeBytes]; omega, ?_, ?_, ?_, ?_⟩
  · rw [load8_after_away _ _ _ _ (Or.inl (by decide)),
        load8_after_away _ _ _ _ (Or.inr (by decide)),
        load8_after_away _ _ _ _ (Or.inl (by decide))]
    exact load8_written _ 1623772 0 (by simp only [size_writeBytes]; omega)
  · rw [load32_after_away _ _ _ _ (Or.inl (by decide)),
        load32_after_away _ _ _ _ (Or.inr (by decide)),
        load32_after_away _ _ _ _ (Or.inl (by decide)),
        load32_after_away _ _ _ _ (Or.inr (by decide)),
        load32_after_away _ _ _ _ (Or.inl (by decide)),
        load32_after_away _ _ _ _ (Or.inr (by simp [le]))]
    exact load_written_word _ _ 8192#32 (by simp only [size_writeBytes]; omega)
  · rw [load32_after_away _ _ _ _ (Or.inl (by decide)),
        load32_after_away _ _ _ _ (Or.inr (by decide)),
        load32_after_away _ _ _ _ (Or.inl (by decide)),
        load32_after_away _ _ _ _ (Or.inr (by decide)),
        load32_after_away _ _ _ _ (Or.inl (by decide)),
        load32_after_away _ _ _ _ (Or.inr (by simp [le])),
        load32_after_away _ _ _ _ (Or.inr (by decide))]
    exact cache_zero_word _ 1623784 0 (by omega) (by decide)
  · rw [load32_after_away _ _ _ _ (Or.inl (by decide)),
        load32_after_away _ _ _ _ (Or.inr (by decide)),
        load32_after_away _ _ _ _ (Or.inl (by decide)),
        load32_after_away _ _ _ _ (Or.inr (by decide)),
        load32_after_away _ _ _ _ (Or.inl (by decide)),
        load32_after_away _ _ _ _ (Or.inr (by simp [le])),
        load32_after_away _ _ _ _ (Or.inr (by decide))]
    exact cache_zero_word _ 1623784 4 (by omega) (by decide)

#print axioms ready_words
#print axioms downcast_type
#print axioms init_stdin
#print axioms isatty
end CatAppletInit
