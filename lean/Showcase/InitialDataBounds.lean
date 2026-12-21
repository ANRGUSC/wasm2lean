/- Prove untouched initialization bytes from active data-segment upper bounds. -/
import Wasm2Lean.Run
import Wasm2Lean.MemCore

namespace Wasm2Lean

def dataAddress (gs : List Value) (o : Instrs) : Nat :=
  match constExpr gs o with | .i32 v => v.toNat | _ => 0

def applyInitData (gs : List Value) (b : ByteArray) (d : Data) : ByteArray :=
  match d.mode with
  | .active _ o =>
    (d.bytes.foldl (fun (acc : ByteArray × Nat) x => (acc.1.set! acc.2 (UInt8.ofNat x), acc.2 + 1)) (b, dataAddress gs o)).1
  | _ => b

def initDataEndsBy (gs : List Value) (addr : Nat) (d : Data) : Bool :=
  match d.mode with
  | .active _ o => decide (dataAddress gs o + d.bytes.length ≤ addr)
  | _ => true

def dataFold (b : ByteArray) (addr : Nat) (bs : List Nat) : ByteArray :=
  (bs.foldl (fun (acc : ByteArray × Nat) x => (acc.1.set! acc.2 (UInt8.ofNat x), acc.2 + 1)) (b, addr)).1

theorem dataFold_size (b : ByteArray) (addr : Nat) (bs : List Nat) :
    (dataFold b addr bs).size = b.size := by
  induction bs generalizing b addr with
  | nil => rfl
  | cons x xs ih =>
    change (dataFold (b.set! addr (UInt8.ofNat x)) (addr+1) xs).size = b.size
    rw [ih, Mem.ba_size_set!]

theorem dataFold_get_past (b : ByteArray) (lo i : Nat) (bs : List Nat)
    (past : lo + bs.length ≤ i) : (dataFold b lo bs).get! i = b.get! i := by
  induction bs generalizing b lo with
  | nil => rfl
  | cons x xs ih =>
    change (dataFold (b.set! lo (UInt8.ofNat x)) (lo+1) xs).get! i = b.get! i
    simp only [List.length_cons] at past
    rw [ih _ _ (by omega), Mem.ba_get!_set!]
    split
    · rename_i h; omega
    · rfl

theorem dataFold_get_before (b : ByteArray) (lo i : Nat) (bs : List Nat)
    (before : i < lo) : (dataFold b lo bs).get! i = b.get! i := by
  induction bs generalizing b lo with
  | nil => rfl
  | cons x xs ih =>
    change (dataFold (b.set! lo (UInt8.ofNat x)) (lo+1) xs).get! i = b.get! i
    rw [ih _ _ (by omega), Mem.ba_get!_set!]
    split
    · rename_i h; omega
    · rfl

/-- A byte within one active initialized region comes from that segment,
    without needing to evaluate the entire initialized memory. -/
theorem dataFold_get_written (b : ByteArray) (lo k : Nat) (bs : List Nat)
    (present : k < bs.length) (fit : lo+k < b.size) :
    (dataFold b lo bs).get! (lo+k) = UInt8.ofNat bs[k] := by
  induction bs generalizing b lo k with
  | nil => simp at present
  | cons x xs ih =>
    cases k with
    | zero =>
      change (dataFold (b.set! lo (UInt8.ofNat x)) (lo+1) xs).get! lo = UInt8.ofNat x
      rw [dataFold_get_before _ _ _ _ (by omega), Mem.ba_get!_set!]
      simp only [Nat.add_zero] at fit
      simp [fit]
    | succ k =>
      have pk : k < xs.length := by simp only [List.length_cons] at present; omega
      have bound : (lo+1)+k < (b.set! lo (UInt8.ofNat x)).size := by rw [Mem.ba_size_set!]; omega
      have ind := ih (b.set! lo (UInt8.ofNat x)) (lo+1) k pk bound
      change (dataFold (b.set! lo (UInt8.ofNat x)) (lo+1) xs).get! (lo+(k+1)) = UInt8.ofNat xs[k]
      rwa [show lo+(k+1) = lo+1+k from by omega]

theorem init_fold_size (gs : List Value) (b : ByteArray) (ds : List Data) :
    (ds.foldl (applyInitData gs) b).size = b.size := by
  induction ds generalizing b with
  | nil => rfl
  | cons d ds ih =>
    rw [List.foldl_cons, ih]
    unfold applyInitData
    split <;> first | exact dataFold_size _ _ _ | rfl

theorem init_fold_byte (gs : List Value) (b : ByteArray) (ds : List Data) (i : Nat)
    (bound : ds.all (initDataEndsBy gs i) = true) :
    (ds.foldl (applyInitData gs) b).get! i = b.get! i := by
  induction ds generalizing b with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.all_cons, Bool.and_eq_true] at bound
    rw [List.foldl_cons, ih _ bound.2]
    unfold applyInitData initDataEndsBy at *
    split <;> first | (rename_i h; simp_all only [decide_eq_true_eq]; exact dataFold_get_past _ _ _ _ bound.1) | rfl

def initGlobalsOf (m : Module) : List Value :=
  m.globals.foldl (fun gs g => gs ++ [constExpr gs g.init]) (m.importedGlobalTypes.map ValType.zero)

theorem init_memory_size {σ : Type} (m : Module) (host : σ) :
    (m.initStore host).mem.size = m.memLimits.min * Mem.pageSize := by
  change (m.datas.foldl (applyInitData (initGlobalsOf m)) (ByteArray.mk (Array.replicate (m.memLimits.min * Mem.pageSize) 0))).size = _
  rw [init_fold_size]
  simp [ByteArray.size]

theorem init_memory_byte_past {σ : Type} (m : Module) (host : σ) (i : Nat)
    (bound : m.datas.all (initDataEndsBy (initGlobalsOf m) i) = true) :
    (m.initStore host).mem.bytes.get! i = 0 := by
  change (m.datas.foldl (applyInitData (initGlobalsOf m)) (ByteArray.mk (Array.replicate (m.memLimits.min * Mem.pageSize) 0))).get! i = _
  rw [init_fold_byte _ _ _ _ bound, Mem.ba_get!]
  simp [Array.getElem?_replicate]
  split <;> rfl

theorem init_memory_last_segment_byte {σ : Type} (m : Module) (host : σ)
    (earlier : List Data) (d : Data) (region : Nat) (offset : Instrs) (a k : Nat)
    (shape : m.datas = earlier ++ [d]) (active : d.mode = .active region offset)
    (location : dataAddress (initGlobalsOf m) offset = a)
    (present : k < d.bytes.length) (fit : a+k < m.memLimits.min * Mem.pageSize) :
    (m.initStore host).mem.bytes.get! (a+k) = UInt8.ofNat d.bytes[k] := by
  change (m.datas.foldl (applyInitData (initGlobalsOf m))
    (ByteArray.mk (Array.replicate (m.memLimits.min * Mem.pageSize) 0))).get! (a+k) = _
  rw [shape, List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil, applyInitData, active, location]
  apply dataFold_get_written
  rw [init_fold_size]
  simpa [ByteArray.size] using fit

#print axioms dataFold_get_written
#print axioms init_memory_last_segment_byte
#print axioms init_memory_size
#print axioms init_memory_byte_past
end Wasm2Lean
