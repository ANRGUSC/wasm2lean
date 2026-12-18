/-
  Wasm2Lean.Cert — lemmas that certificates are assembled from.

  Nothing here is trusted: every statement is proved from the definitions in
  `Semantics` and `Decode` and checked by the kernel.  The lifter uses them to
  split one large certificate into many small ones:

  * `loopK_succ`, `invoke_succ`: one unfolding step of the interpreter, stated as
    equations so that a certificate can take the step without the kernel choosing
    what to unfold;
  * `Decode.Chunk` and the lemmas below it: the decode certificate of a module is
    composed from one certificate per function body and per section, and byte
    strings that are only skipped or copied (data segments, custom sections) are
    never unpacked by the kernel.
-/
import Wasm2Lean.Semantics
import Wasm2Lean.Decode
namespace Wasm2Lean

theorem loopK_succ {α : Type} (body : Config → (Res → α) → α) (np nr : Nat) (below : List Value)
    (k : Res → α) (f : Nat) (c : Config) :
    loopK body np nr below k (f + 1) c =
      body c (loopStepK (loopK body np nr below k f) np nr below k) := rfl

theorem loopK_zero {α : Type} (body : Config → (Res → α) → α) (np nr : Nat) (below : List Value)
    (k : Res → α) (c : Config) : loopK body np nr below k 0 c = k .oof := rfl

/-- Entering a defined function: one step of `invoke`. -/
theorem invoke_succ (host : Host) (fuel : Nat) (m : Module) (f : Nat) (args : List Value) (st : Store)
    (fn : Func) (hi : decide (f < m.nImportedFuncs) = false)
    (hf : m.funcs[f - m.nImportedFuncs]? = some fn) :
    invoke host (fuel + 1) m f args st =
      execK fn.body (mkEnv m host fuel) ⟨[], args ++ fn.locals.map ValType.zero, st⟩
        (finishK (m.nResults fn.type)) := by
  have h : ¬ f < m.nImportedFuncs := by simpa using hi
  simp only [invoke, h, ite_false, hf, mkEnv]

theorem invoke_zero (host : Host) (m : Module) (f : Nat) (args : List Value) (st : Store) :
    invoke host 0 m f args st = .oof := rfl

namespace Decode

/-! ### byte chunks -/

/-- `c` puts exactly `n` bytes in front of its argument. -/
def Chunk (c : List Nat → List Nat) (n : Nat) : Prop :=
  ∃ l : List Nat, l.length = n ∧ ∀ rest, c rest = l ++ rest

theorem Chunk.id : Chunk (fun r => r) 0 := ⟨[], rfl, fun _ => rfl⟩

theorem unpackBytes_eq (n x : Nat) (rest : List Nat) :
    unpackBytes n x rest = unpackBytes n x [] ++ rest := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp only [unpackBytes, List.cons_append]; rw [ih]

theorem unpackBytes_length (n x : Nat) : (unpackBytes n x []).length = n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp only [unpackBytes, List.length_cons, ih]

theorem Chunk.unpack (n x : Nat) : Chunk (unpackBytes n x) n :=
  ⟨unpackBytes n x [], unpackBytes_length n x, unpackBytes_eq n x⟩

theorem Chunk.cons (b : Nat) {c : List Nat → List Nat} {n : Nat} (h : Chunk c n) :
    Chunk (fun r => b :: c r) (n + 1) := by
  obtain ⟨l, hl, hc⟩ := h
  exact ⟨b :: l, by simp [hl], fun rest => by simp [hc]⟩

theorem Chunk.comp {c1 c2 : List Nat → List Nat} {n1 n2 : Nat} (h1 : Chunk c1 n1) (h2 : Chunk c2 n2) :
    Chunk (fun r => c1 (c2 r)) (n1 + n2) := by
  obtain ⟨l1, hl1, hc1⟩ := h1
  obtain ⟨l2, hl2, hc2⟩ := h2
  exact ⟨l1 ++ l2, by simp [hl1, hl2], fun rest => by simp [hc1, hc2]⟩

theorem takeN_append (l rest : List Nat) : takeN l.length (l ++ rest) = some (l, rest) := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [takeN, ih]

theorem dropN_append (l rest : List Nat) : dropN l.length (l ++ rest) = some rest := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [dropN, ih]

/-- Taking a whole chunk: the kernel does not look at the bytes. -/
theorem takeN_chunk {c : List Nat → List Nat} {n : Nat} (h : Chunk c n) (rest : List Nat) :
    takeN n (c rest) = some (c [], rest) := by
  obtain ⟨l, hl, hc⟩ := h
  subst hl
  rw [hc rest, hc [], List.append_nil]
  exact takeN_append l rest

theorem dropN_chunk {c : List Nat → List Nat} {n : Nat} (h : Chunk c n) (rest : List Nat) :
    dropN n (c rest) = some rest := by
  obtain ⟨l, hl, hc⟩ := h
  subst hl
  rw [hc rest]
  exact dropN_append l rest

/-! ### vectors -/

theorem vecN_nil {α : Type} (p : List Nat → P α) (bs : List Nat) : vecN p 0 bs = some ([], bs) := rfl

theorem vecN_cons {α : Type} {p : List Nat → P α} {n : Nat} {bs r r' : List Nat} {a : α} {as : List α}
    (h1 : p bs = some (a, r)) (h2 : vecN p n r = some (as, r')) :
    vecN p (n + 1) bs = some (a :: as, r') := by
  simp only [vecN, h1, h2]

theorem vec_of {α : Type} {p : List Nat → P α} {bs r r' : List Nat} {n : Nat} {as : List α}
    (hu : u32 bs = some (n, r)) (hv : vecN p n r = some (as, r')) : vec p bs = some (as, r') := by
  simp only [vec, hu, hv]

theorem bytesVec_of {bs r r' b : List Nat} {n : Nat}
    (hu : u32 bs = some (n, r)) (ht : takeN n r = some (b, r')) : bytesVec bs = some (b, r') := by
  simp only [bytesVec, hu, ht]

/-! ### data segments -/

theorem data_active0 {bs0 bs r1 r3 b : List Nat} {off : Instrs}
    (hf : u32 bs0 = some (0, bs)) (he : expr true bs = some (off, r1))
    (hb : bytesVec r1 = some (b, r3)) : data bs0 = some (⟨.active 0 off, b⟩, r3) := by
  simp [data, hf, he, hb]

theorem data_passive {bs0 bs r3 b : List Nat}
    (hf : u32 bs0 = some (1, bs)) (hb : bytesVec bs = some (b, r3)) :
    data bs0 = some (⟨.passive, b⟩, r3) := by
  simp [data, hf, hb]

theorem data_active {bs0 bs r0 r1 r3 b : List Nat} {mi : Nat} {off : Instrs}
    (hf : u32 bs0 = some (2, bs)) (hm : u32 bs = some (mi, r0)) (he : expr true r0 = some (off, r1))
    (hb : bytesVec r1 = some (b, r3)) : data bs0 = some (⟨.active mi off, b⟩, r3) := by
  simp [data, hf, hm, he, hb]

/-! ### sections -/

theorem sectionBody_code {body : List Nat} {raw : Raw} {cs : List (List ValType × Instrs)} (dc : Bool)
    (hdc : raw.dataCount.isSome = dc) (h : vec (code dc) body = some (cs, [])) :
    sectionBody 10 body raw = some { raw with codes := cs } := by
  subst hdc
  simp [sectionBody, whole, h]

theorem sectionBody_data {body : List Nat} {raw : Raw} {ds : List Data}
    (h : vec data body = some (ds, [])) : sectionBody 11 body raw = some { raw with datas := ds } := by
  simp [sectionBody, whole, h]

theorem customSection_of {size : Nat} {r r1 rest nm : List Nat} (hn : name r = some (nm, r1))
    (hle : decide (lebSize 5 r + nm.length ≤ size) = true)
    (hd : dropN (size - (lebSize 5 r + nm.length)) r1 = some rest) :
    customSection size r = some rest := by
  have h : lebSize 5 r + nm.length ≤ size := by simpa using hle
  simp [customSection, hn, h, hd]

theorem sections_nil (f prev : Nat) (raw : Raw) : sections (f + 1) prev [] raw = some raw := rfl

theorem sections_custom {f prev size : Nat} {bs r rest : List Nat} {raw : Raw} {out : Option Raw}
    (hu : u32 bs = some (size, r)) (hc : customSection size r = some rest)
    (hn : sections f prev rest raw = out) : sections (f + 1) prev (0 :: bs) raw = out := by
  simp [sections, hu, hc, hn]

theorem sections_sec {f prev id size : Nat} {bs r body rest : List Nat} {raw raw' : Raw}
    {out : Option Raw} (h0 : decide (id = 0) = false) (hr : decide (prev < sectionRank id) = true)
    (hu : u32 bs = some (size, r)) (ht : takeN size r = some (body, rest))
    (hb : sectionBody id body raw = some raw')
    (hn : sections f (sectionRank id) rest raw' = out) :
    sections (f + 1) prev (id :: bs) raw = out := by
  have h0' : ¬ id = 0 := by simpa using h0
  have hr' : prev < sectionRank id := by simpa using hr
  simp [sections, hu, h0', hr', ht, hb, hn]

end Decode

/-- The decode certificate of a module, from the certificate of its sections. -/
theorem decode_of {rest : List Nat} {raw : Decode.Raw} {fs : List Func}
    (hs : Decode.sections 1000000 0 rest {} = some raw)
    (hz : Decode.zipFuncs raw.funcTys raw.codes = some fs)
    (hd : Decode.dataCountOk raw.dataCount raw.datas.length = true) :
    decode (0x00 :: 0x61 :: 0x73 :: 0x6D :: 0x01 :: 0x00 :: 0x00 :: 0x00 :: rest) =
      some { types := raw.types, imports := raw.imports, funcs := fs, tables := raw.tables,
             mems := raw.mems, globals := raw.globals, exports := raw.exports,
             start := raw.start, elems := raw.elems, datas := raw.datas,
             dataCount := raw.dataCount } := by
  simp [decode, hs, hz, hd]

end Wasm2Lean
