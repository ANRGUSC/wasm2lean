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

#print axioms init_memory_size
#print axioms init_memory_byte_past
end Wasm2Lean
