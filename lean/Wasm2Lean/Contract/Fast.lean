/-
  Wasm2Lean.Contract.Fast — the symbolic executor again, for the kernel.

  `cx` turns code into closures before it sees a state.  The kernel keeps the value of a closed
  term, so the code of a loop is taken apart once and not in every round.  `cx_eq` and
  `runF_eq` say that the result is that of `sx` and `runC`.
-/
import Wasm2Lean.Contract.Search
set_option linter.unusedVariables false
noncomputable section
namespace Wasm2Lean.Contract
open T
variable {α : Type}

abbrev KO (α : Type) := List SV → List SV → List SV → Tr → Dec → Tree α
/-- compiled code: state, what to do at the end, what to do at a jump or return -/
structure Clo (α : Type) where
  run : List SV → List SV → List SV → Tr → Dec → KO α → (SR → Tree α) → Tree α
structure CloK (α : Type) where
  run : SR → Tree α

abbrev Cal (α : Type) := Nat → List SV → List SV → Tr → Dec → CK α → Tree α

def getL (l : List SV) (i : Nat) : Option SV :=
  @List.rec SV (fun _ => Nat → Option SV) (fun _ => none) (fun y _ ih n => @Nat.rec (fun _ => Option SV) (some y) (fun m _ => ih m) n) l i
theorem getL_eq : ∀ (l : List SV) (i : Nat), getL l i = l[i]?
  | [], _ => rfl
  | y :: r, 0 => rfl
  | y :: r, i+1 => by rw [List.getElem?_cons_succ, ← getL_eq r i]; rfl
def setL (l : List SV) (i : Nat) (x : SV) : List SV :=
  @List.rec SV (fun _ => Nat → List SV) (fun _ => []) (fun y r ih n => @Nat.rec (fun _ => List SV) (x :: r) (fun m _ => y :: ih m) n) l i
theorem setL_eq : ∀ (l : List SV) (i : Nat) (x : SV), setL l i x = l.set i x
  | [], _, _ => rfl
  | y :: r, 0, _ => rfl
  | y :: r, i+1, x => by rw [List.set_cons_succ, ← setL_eq r i]; rfl
/-- `l.take n ++ b` -/
def takeA (l b : List SV) (n : Nat) : List SV :=
  @List.rec SV (fun _ => Nat → List SV) (fun _ => b) (fun y _ ih n => @Nat.rec (fun _ => List SV) b (fun m _ => y :: ih m) n) l n
theorem takeA_eq : ∀ (l b : List SV) (n : Nat), takeA l b n = l.take n ++ b
  | [], _, _ => by simp [takeA]
  | y :: r, b, 0 => rfl
  | y :: r, b, n+1 => by rw [List.take_succ_cons, List.cons_append, ← takeA_eq r b n]; rfl

def branchC (C : Cfg) (t : T) (stk loc glo : List SV) (mem : Tr) (dec : Dec) (kt kf : Dec → Tree α) : Tree α :=
  match t with
  | .c n => match n with
    | 0 => kf dec
    | _+1 => kt dec
  | t =>
    match dec with
    | .tt d => .br t (kt d) .dead
    | .ff d => .br t .dead (kf d)
    | .bo d e => .br t (kt d) (kf e)
    | dec => branch C t ⟨stk, loc, glo, mem, dec⟩ (fun s => kt s.dec) (fun s => kf s.dec)

theorem branch_dec (C : Cfg) (t : T) (stk loc glo mem dec) (kt kf : S → Tree α) :
    branch C t ⟨stk, loc, glo, mem, dec⟩ kt kf =
      branch C t ⟨stk, loc, glo, mem, dec⟩ (fun s => kt ⟨stk, loc, glo, mem, s.dec⟩) (fun s => kf ⟨stk, loc, glo, mem, s.dec⟩) := by
  unfold branch
  cases t with
  | c n => cases n <;> rfl
  | _ => cases dec <;> try rfl
theorem branchC_eq (C : Cfg) (t : T) (stk loc glo mem dec) (kt kf : S → Tree α) :
    branchC C t stk loc glo mem dec (fun d => kt ⟨stk, loc, glo, mem, d⟩) (fun d => kf ⟨stk, loc, glo, mem, d⟩) =
    branch C t ⟨stk, loc, glo, mem, dec⟩ kt kf := by
  rw [branch_dec C t]
  cases t with
  | c n => cases n <;> rfl
  | _ => cases dec <;> rfl

def J (kok : KO α) (kx : SR → Tree α) : SR → Tree α
  | .ok ⟨stk, loc, glo, mem, dec⟩ => kok stk loc glo mem dec
  | r => kx r

def b32C (f : T → T → T) : Clo α := ⟨fun stk loc glo mem dec k _ =>
  match stk with
  | .i32 b :: .i32 a :: stk => k (.i32 (f a b) :: stk) loc glo mem dec
  | _ => .bad 5 (c 0)⟩
def b64C (f : T → T → T) : Clo α := ⟨fun stk loc glo mem dec k _ =>
  match stk with
  | .i64 b :: .i64 a :: stk => k (.i64 (f a b) :: stk) loc glo mem dec
  | _ => .bad 5 (c 0)⟩
def u32C (f : T → SV) : Clo α := ⟨fun stk loc glo mem dec k _ =>
  match stk with
  | .i32 a :: stk => k (f a :: stk) loc glo mem dec
  | _ => .bad 5 (c 0)⟩
def u64C (f : T → SV) : Clo α := ⟨fun stk loc glo mem dec k _ =>
  match stk with
  | .i64 a :: stk => k (f a :: stk) loc glo mem dec
  | _ => .bad 5 (c 0)⟩
def r64C (f : T → T → T) : Clo α := ⟨fun stk loc glo mem dec k _ =>
  match stk with
  | .i64 b :: .i64 a :: stk => k (.i32 (f a b) :: stk) loc glo mem dec
  | _ => .bad 5 (c 0)⟩
def cstC (x : SV) : Clo α := ⟨fun stk loc glo mem dec k _ => k (x :: stk) loc glo mem dec⟩

/-- any plain instruction, by the slow executor -/
def slowC (i : Instr) (C : Cfg) (call : Cal α) : Clo α :=
  ⟨fun stk loc glo mem dec k kx => splain i C call ⟨stk, loc, glo, mem, dec⟩ (J k kx)⟩

def ldC (L : Lay) (n off : Nat) (f : T → SV) : Clo α := ⟨fun stk loc glo mem dec k _ =>
  match stk with
  | .i32 a :: stk =>
    match resolve L a off n with
    | some (sp, o) => k (f (fuse (L.rdN mem sp n o)) :: stk) loc glo mem dec
    | none => .bad 2 a
  | _ => .bad 5 (c 0)⟩
def st32C (L : Lay) (n off : Nat) : Clo α := ⟨fun stk loc glo mem dec k _ =>
  match stk with
  | .i32 x :: .i32 a :: stk =>
    match resolve L a off n with
    | some (sp, o) => k stk loc glo (L.wrN mem sp (bys n x) o) dec
    | none => .bad 2 a
  | _ => .bad 5 (c 0)⟩
def st64C (L : Lay) (n off : Nat) : Clo α := ⟨fun stk loc glo mem dec k _ =>
  match stk with
  | .i64 x :: .i32 a :: stk =>
    match resolve L a off n with
    | some (sp, o) => k stk loc glo (L.wrN mem sp (bys n x) o) dec
    | none => .bad 2 a
  | _ => .bad 5 (c 0)⟩

def plC (i : Instr) (C : Cfg) (call : Cal α) : Clo α :=
  match i with
  | .localGet i => ⟨fun stk loc glo mem dec k _ => match getL loc i with
      | some x => k (x :: stk) loc glo mem dec
      | none => .bad 5 (c 0)⟩
  | .localSet i => ⟨fun stk loc glo mem dec k _ => match stk with
      | x :: stk => k stk (setL loc i x) glo mem dec
      | _ => .bad 5 (c 0)⟩
  | .localTee i => ⟨fun stk loc glo mem dec k _ => match stk with
      | x :: stk => k (x :: stk) (setL loc i x) glo mem dec
      | _ => .bad 5 (c 0)⟩
  | .drop => ⟨fun stk loc glo mem dec k _ => match stk with
      | _ :: stk => k stk loc glo mem dec
      | _ => .bad 5 (c 0)⟩
  | .br l => ⟨fun stk loc glo mem dec _ kx => kx (.br l ⟨stk, loc, glo, mem, dec⟩)⟩
  | .ret => ⟨fun stk loc glo mem dec _ kx => kx (.ret ⟨stk, loc, glo, mem, dec⟩)⟩
  | .brIf l => ⟨fun stk loc glo mem dec k kx => match stk with
      | .i32 q :: stk => branchC C q stk loc glo mem dec (fun d => kx (.br l ⟨stk, loc, glo, mem, d⟩)) (fun d => k stk loc glo mem d)
      | _ => .bad 5 (c 0)⟩
  | .i32Const n => cstC (.i32 (c n.toNat))
  | .i64Const n => cstC (.i64 (c n.toNat))
  | .ibinop .w32 .add => b32C (mkAdd false)
  | .ibinop .w32 .sub => b32C (mkSub false)
  | .ibinop .w32 .and => b32C (mkAnd false)
  | .ibinop .w32 .or => b32C (mkOr false)
  | .ibinop .w32 .xor => b32C (mkXor false)
  | .ibinop .w32 .shl => b32C (mkShl false)
  | .ibinop .w32 .shrU => b32C (mkShr false)
  | .ibinop .w32 .mul => b32C (mkBin false .mul)
  | .ibinop .w64 .add => b64C (mkAdd true)
  | .ibinop .w64 .sub => b64C (mkSub true)
  | .ibinop .w64 .and => b64C (mkAnd true)
  | .ibinop .w64 .or => b64C (mkOr true)
  | .ibinop .w64 .xor => b64C (mkXor true)
  | .ibinop .w64 .shl => b64C (mkShl true)
  | .ibinop .w64 .shrU => b64C (mkShr true)
  | .ibinop .w64 .mul => b64C (mkBin true .mul)
  | .ieqz .w32 => u32C fun a => .i32 (mkRel false .eq a (c 0))
  | .ieqz .w64 => u64C fun a => .i32 (mkRel true .eq a (c 0))
  | .irelop .w32 op => b32C (mkRel false op)
  | .irelop .w64 op => r64C (mkRel true op)
  | .cvt .wrapI64 => u64C fun a => .i32 (mkTr a)
  | .cvt .extendI32U => u32C fun a => .i64 a
  | .cvt .extendI32S => u32C fun a => .i64 (mkSx 32 64 a)
  | .load .i32 _ off => ldC C.L 4 off .i32
  | .load .i64 _ off => ldC C.L 8 off .i64
  | .load .i32_8u _ off => ldC C.L 1 off .i32
  | .load .i32_16u _ off => ldC C.L 2 off .i32
  | .load .i64_8u _ off => ldC C.L 1 off .i64
  | .load .i64_32u _ off => ldC C.L 4 off .i64
  | .load .i32_8s _ off => ldC C.L 1 off fun x => .i32 (mkSx 8 32 x)
  | .store .i32 _ off => st32C C.L 4 off
  | .store .i64 _ off => st64C C.L 8 off
  | .store .i32_8 _ off => st32C C.L 1 off
  | .store .i32_16 _ off => st32C C.L 2 off
  | .store .i64_8 _ off => st64C C.L 1 off
  | i => slowC i C call

theorem plC_eq (i : Instr) (C : Cfg) (call : Cal α) (stk loc glo mem dec) (k : KO α) (kx : SR → Tree α) :
    (plC i C call).run stk loc glo mem dec k kx = splain i C call ⟨stk, loc, glo, mem, dec⟩ (J k kx) := by
  cases i with
  | localGet i => simp only [plC, splain, getL_eq]; cases loc[i]? <;> rfl
  | localSet i => simp only [plC, splain, setL_eq]; cases stk <;> rfl
  | localTee i => simp only [plC, splain, setL_eq]; cases stk <;> rfl
  | drop => cases stk <;> rfl
  | br l => rfl
  | ret => rfl
  | brIf l =>
    rcases stk with _ | ⟨(q | q | q | q), stk⟩ <;> try rfl
    simp only [plC, splain]
    exact branchC_eq C q stk loc glo mem dec (fun s => J k kx (.br l s)) (fun s => J k kx (.ok s))
  | i32Const n => rfl
  | i64Const n => rfl
  | ibinop w op =>
    cases w <;> cases op <;> first
      | rfl
      | (rcases stk with _ | ⟨(b | b | b | b), _ | ⟨(a | a | a | a), stk⟩⟩ <;> rfl)
  | ieqz w => cases w <;> rcases stk with _ | ⟨(q | q | q | q), stk⟩ <;> rfl
  | irelop w op => cases w <;> rcases stk with _ | ⟨(b | b | b | b), _ | ⟨(a | a | a | a), stk⟩⟩ <;> rfl
  | cvt op => cases op <;> first | rfl | (rcases stk with _ | ⟨(q | q | q | q), stk⟩ <;> rfl)
  | load op al off =>
    cases op <;> first
      | rfl
      | (rcases stk with _ | ⟨(a | a | a | a), stk⟩ <;> first
          | rfl
          | (simp only [plC, splain, ldC, ldSize, ldVal]
             generalize resolve C.L a off _ = r
             cases r <;> rfl))
  | store op al off =>
    cases op <;> first
      | rfl
      | (rcases stk with _ | ⟨(b | b | b | b), _ | ⟨(a | a | a | a), stk⟩⟩ <;> first
          | rfl
          | (simp only [plC, splain, st32C, st64C, stBytes, length_bys]
             generalize resolve C.L a off _ = r
             cases r <;> rfl))
  | _ => rfl

def loopC (body : Clo α) (np nr : Nat) (below : List SV) (k : KO α) (kx : SR → Tree α) : Nat → KO α
  | 0, _, _, _, _, _ => .bad 11 (c 0)
  | f+1, stk, loc, glo, mem, dec => body.run stk loc glo mem dec
      (fun stk loc glo mem dec => k (takeA stk below nr) loc glo mem dec)
      (fun
        | .br 0 ⟨stk, loc, glo, mem, dec⟩ => loopC body np nr below k kx f (takeA stk [] np) loc glo mem dec
        | .br (l+1) s => kx (.br l s)
        | r => kx r)

def blkX (n : Nat) (below : List SV) (k : KO α) (kx : SR → Tree α) : SR → Tree α
  | .br 0 ⟨stk, loc, glo, mem, dec⟩ => k (takeA stk below n) loc glo mem dec
  | .br (l+1) s => kx (.br l s)
  | r => kx r

mutual
  def cx : Instrs → Cfg → Nat → Cal α → Clo α
    | .nil => fun _ _ _ => ⟨fun stk loc glo mem dec k _ => k stk loc glo mem dec⟩
    | .cons i is => fun C F call =>
      ⟨fun stk loc glo mem dec k kx => (cxI i C F call).run stk loc glo mem dec
        (fun stk loc glo mem dec => (cx is C F call).run stk loc glo mem dec k kx) kx⟩
  def cxI : Instr → Cfg → Nat → Cal α → Clo α
    | .block bt body => fun C F call => ⟨fun stk loc glo mem dec k kx =>
        let below := stk.drop (C.m.blockParams bt)
        (cx body C F call).run (takeA stk [] (C.m.blockParams bt)) loc glo mem dec
          (fun stk loc glo mem dec => k (takeA stk below (C.m.blockResults bt)) loc glo mem dec)
          (blkX (C.m.blockResults bt) below k kx)⟩
    | .loop bt body => fun C F call => ⟨fun stk loc glo mem dec k kx =>
        loopC (cx body C F call) (C.m.blockParams bt) (C.m.blockResults bt) (stk.drop (C.m.blockParams bt)) k kx F
          (takeA stk [] (C.m.blockParams bt)) loc glo mem dec⟩
    | .ite bt thn els => fun C F call => ⟨fun stk loc glo mem dec k kx =>
        match stk with
        | .i32 q :: stk =>
          let below := stk.drop (C.m.blockParams bt)
          let stk' := takeA stk [] (C.m.blockParams bt)
          branchC C q stk' loc glo mem dec
            (fun d => (cx thn C F call).run stk' loc glo mem d
              (fun stk loc glo mem dec => k (takeA stk below (C.m.blockResults bt)) loc glo mem dec)
              (blkX (C.m.blockResults bt) below k kx))
            (fun d => (cx els C F call).run stk' loc glo mem d
              (fun stk loc glo mem dec => k (takeA stk below (C.m.blockResults bt)) loc glo mem dec)
              (blkX (C.m.blockResults bt) below k kx))
        | _ => .bad 5 (c 0)⟩
    | i => fun C _ call => plC i C call
end

theorem takeA_nil (l : List SV) (n : Nat) : takeA l [] n = l.take n := by rw [takeA_eq, List.append_nil]

theorem blk_J (n : Nat) (below : List SV) (k : KO α) (kx : SR → Tree α) :
    J (fun stk loc glo mem dec => k (takeA stk below n) loc glo mem dec) (blkX n below k kx) = blockS n below (J k kx) := by
  funext r
  cases r with
  | ok s => simp only [J, takeA_eq]
  | br l s => cases l with
    | zero => simp only [J, blkX, takeA_eq]
    | succ l => rfl
  | ret s => rfl

theorem loopC_eq (body : Clo α) (bs : S → (SR → Tree α) → Tree α)
    (hb : ∀ stk loc glo mem dec k kx, body.run stk loc glo mem dec k kx = bs ⟨stk, loc, glo, mem, dec⟩ (J k kx))
    (np nr : Nat) (below : List SV) (k : KO α) (kx : SR → Tree α) : ∀ F stk loc glo mem dec,
    loopC body np nr below k kx F stk loc glo mem dec = loopS bs np nr below (J k kx) F ⟨stk, loc, glo, mem, dec⟩
  | 0, _, _, _, _, _ => rfl
  | F+1, stk, loc, glo, mem, dec => by
    simp only [loopC, loopS, hb]
    congr 1
    funext r
    cases r with
    | ok s => simp only [J, takeA_eq]
    | br l s => cases l with
      | zero => simp only [J, takeA_nil]; exact loopC_eq body bs hb np nr below k kx F _ _ _ _ _
      | succ l => rfl
    | ret s => rfl

mutual
  theorem cx_eq (C : Cfg) (F : Nat) (call : Cal α) : ∀ (is : Instrs) stk loc glo mem dec k kx,
      (cx is C F call).run stk loc glo mem dec k kx = sx is C F call ⟨stk, loc, glo, mem, dec⟩ (J k kx)
    | .nil, _, _, _, _, _, _, _ => rfl
    | .cons i is, stk, loc, glo, mem, dec, k, kx => by
      simp only [cx, sx]
      rw [cxI_eq C F call i]
      congr 1
      funext r
      cases r with
      | ok s => exact cx_eq C F call is _ _ _ _ _ k kx
      | _ => rfl
  theorem cxI_eq (C : Cfg) (F : Nat) (call : Cal α) : ∀ (i : Instr) stk loc glo mem dec k kx,
      (cxI i C F call).run stk loc glo mem dec k kx = sxI i C F call ⟨stk, loc, glo, mem, dec⟩ (J k kx)
    | .block bt body, stk, loc, glo, mem, dec, k, kx => by
      simp only [cxI, sxI]
      rw [cx_eq C F call body, blk_J, takeA_nil]
    | .loop bt body, stk, loc, glo, mem, dec, k, kx => by
      simp only [cxI, sxI]
      rw [loopC_eq _ (fun s' k' => sx body C F call s' k') (cx_eq C F call body), takeA_nil]
    | .ite bt thn els, stk, loc, glo, mem, dec, k, kx => by
      rcases stk with _ | ⟨(q | q | q | q), stk⟩ <;> try rfl
      simp only [cxI, sxI]
      rw [← branchC_eq, takeA_nil]
      congr 1 <;> funext d
      · rw [cx_eq C F call thn, blk_J]
      · rw [cx_eq C F call els, blk_J]
    | .unreachable, _, _, _, _, _, _, _
    | .nop, _, _, _, _, _, _, _
    | .br _, _, _, _, _, _, _, _
    | .brIf _, _, _, _, _, _, _, _
    | .brTable _ _, _, _, _, _, _, _, _
    | .ret, _, _, _, _, _, _, _
    | .call _, _, _, _, _, _, _, _
    | .callIndirect _ _, _, _, _, _, _, _, _
    | .drop, _, _, _, _, _, _, _
    | .select _, _, _, _, _, _, _, _
    | .localGet _, _, _, _, _, _, _, _
    | .localSet _, _, _, _, _, _, _, _
    | .localTee _, _, _, _, _, _, _, _
    | .globalGet _, _, _, _, _, _, _, _
    | .globalSet _, _, _, _, _, _, _, _
    | .load _ _ _, _, _, _, _, _, _, _
    | .store _ _ _, _, _, _, _, _, _, _
    | .memorySize, _, _, _, _, _, _, _
    | .memoryGrow, _, _, _, _, _, _, _
    | .memoryCopy, _, _, _, _, _, _, _
    | .memoryFill, _, _, _, _, _, _, _
    | .i32Const _, _, _, _, _, _, _, _
    | .i64Const _, _, _, _, _, _, _, _
    | .f32Const _, _, _, _, _, _, _, _
    | .f64Const _, _, _, _, _, _, _, _
    | .iunop _ _, _, _, _, _, _, _, _
    | .ibinop _ _, _, _, _, _, _, _, _
    | .ieqz _, _, _, _, _, _, _, _
    | .irelop _ _, _, _, _, _, _, _, _
    | .cvt _, _, _, _, _, _, _, _
    | .fnum _, _, _, _, _, _, _, _
    | .other _ _ _, _, _, _, _, _, _, _ => by simp only [cxI, sxI]; exact plC_eq _ C call _ _ _ _ _ _ _
end

def sinvF (C : Cfg) : Nat → Cal α
  | 0, _, _, _, _, _, _ => .bad 11 (c 0)
  | F+1, f, args, glo, mem, dec, k =>
    bif Nat.blt f C.m.nImportedFuncs then .bad 6 (c f) else
    match C.m.funcs[Nat.sub f C.m.nImportedFuncs]? with
    | some fn => match svZeros fn.locals with
      | some zs => (cx fn.body C F (sinvF C F)).run [] (args ++ zs) glo mem dec
          (fun stk _ glo mem dec => k ((stk.take (C.m.nResults fn.type)).reverse) glo mem dec) (sfin (C.m.nResults fn.type) k)
      | none => .bad 5 (c 0)
    | none => .bad 5 (c 0)

theorem sinvF_eq (C : Cfg) : ∀ F, (sinvF C F : Cal α) = sinv C F
  | 0 => rfl
  | F+1 => by
    funext f args glo mem dec k
    simp only [sinvF, sinv, sinvF_eq C F]
    cases Nat.blt f C.m.nImportedFuncs <;> simp only [Bool.cond_true, Bool.cond_false]
    cases C.m.funcs[Nat.sub f C.m.nImportedFuncs]? with
    | none => rfl
    | some fn =>
      simp only []
      cases svZeros fn.locals with
      | none => rfl
      | some zs =>
        simp only [cx_eq]
        congr 1
        funext r
        cases r <;> rfl

def runF (C : Cfg) (ps : List PK) (F f : Nat) (d : Dec) : Tree Out :=
  sinvF C F f (argsOf C.L.fix ps 0 0) (gloOf C.m) .nil d fun rs glo mem _ =>
    .done ⟨rs, regsOf C.L mem 0 C.L.lens, glo, ownW (mem.keys [])⟩
theorem runF_eq (C : Cfg) (ps : List PK) (F f : Nat) (d : Dec) : runF C ps F f d = runC C ps F f d := by
  unfold runF runC; rw [sinvF_eq]
theorem runC_eq (C : Cfg) (ps : List PK) (F f : Nat) (d : Dec) : runC C ps F f d = runF C ps F f d := (runF_eq ..).symm
end Wasm2Lean.Contract
