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

/-! ### the memory trie, by its recursor

The kernel spends most of a run in the memory.  These versions of `Tr.get` and `Tr.set` use the
recursor directly and shift the key from level to level. -/

def getR (t : Tr) : Nat → Nat → Option Ch :=
  @Tr.rec (fun _ => Nat → Nat → Option Ch) (fun _ _ => none)
    (fun k' x _ k => @Bool.rec (fun _ => Option Ch) none (some x) (Nat.beq k k'))
    (fun _ _ hl hr q k => @Nat.rec (fun _ => Option Ch) (hl (Nat.shiftRight q 1) k) (fun _ _ => hr (Nat.shiftRight q 1) k) (Nat.land q 1))
    (fun _ _ ha hb q k => @Option.rec Ch (fun _ => Option Ch) (hb q k) (fun x => some x) (ha q k)) t
theorem land1 (q : Nat) : Nat.land q 1 = 0 ∨ Nat.land q 1 = 1 := by
  have : Nat.land q 1 = q % 2 := Nat.and_two_pow_sub_one_eq_mod q 1
  omega
theorem shift1 (k d : Nat) : Nat.shiftRight (Nat.shiftRight k d) 1 = Nat.shiftRight k (Nat.add d 1) := by
  show (k >>> d) >>> 1 = k >>> (d + 1); rw [Nat.shiftRight_add]
theorem getR_eq : ∀ (t : Tr) (d k : Nat), getR t (Nat.shiftRight k d) k = t.get d k
  | .nil, _, _ => rfl
  | .leaf k' x, d, k => by simp only [getR, Tr.get]; cases Nat.beq k k' <;> rfl
  | .node l r, d, k => by
    have hl := getR_eq l (Nat.add d 1) k
    have hr := getR_eq r (Nat.add d 1) k
    simp only [getR] at hl hr
    simp only [getR, Tr.get, Tr.bit, shift1]
    rcases land1 (Nat.shiftRight k d) with h | h <;> rw [h]
    · exact hl
    · exact hr
  | .both a b, d, k => by
    have ha := getR_eq a d k
    have hb := getR_eq b d k
    simp only [getR] at ha hb
    simp only [getR, Tr.get, ha, hb]
    cases a.get d k <;> rfl

def setR (t : Tr) : Nat → Nat → Nat → Ch → Tr :=
  @Tr.rec (fun _ => Nat → Nat → Nat → Ch → Tr) (fun _ _ k x => .leaf k x)
    (fun k' x' d _ k x => @Bool.rec (fun _ => Tr) (Tr.join 24 d k' x' k x) (.leaf k x) (Nat.beq k k'))
    (fun l r hl hr d q k x => @Nat.rec (fun _ => Tr) (.node (hl (Nat.add d 1) (Nat.shiftRight q 1) k x) r)
      (fun _ _ => .node l (hr (Nat.add d 1) (Nat.shiftRight q 1) k x)) (Nat.land q 1))
    (fun _ b ha _ d q k x => .both (ha d q k x) b) t
theorem setR_eq : ∀ (t : Tr) (d k : Nat) (x : Ch), setR t d (Nat.shiftRight k d) k x = t.set d k x
  | .nil, _, _, _ => rfl
  | .leaf k' x', d, k, x => by simp only [setR, Tr.set]; cases Nat.beq k k' <;> rfl
  | .node l r, d, k, x => by
    have hl := setR_eq l (Nat.add d 1) k x
    have hr := setR_eq r (Nat.add d 1) k x
    simp only [setR] at hl hr
    simp only [setR, Tr.set, Tr.bit, shift1]
    rcases land1 (Nat.shiftRight k d) with h | h <;> rw [h]
    · exact congrArg (fun y => Tr.node y r) hl
    · exact congrArg (fun y => Tr.node l y) hr
  | .both a b, d, k, x => by
    have ha := setR_eq a d k x
    simp only [setR] at ha
    simp only [setR, Tr.set, ha]

def getChF (L : Lay) (t : Tr) (sp w : Nat) : Ch :=
  @Option.rec Ch (fun _ => Ch) ⟨L.dflt sp (Nat.mul w 4), L.dflt sp (Nat.add (Nat.mul w 4) 1), L.dflt sp (Nat.add (Nat.mul w 4) 2), L.dflt sp (Nat.add (Nat.mul w 4) 3)⟩
    (fun x => x) (getR t (Nat.add (Nat.mul w 8) sp) (Nat.add (Nat.mul w 8) sp))
theorem getChF_eq : getChF = Lay.getCh := by
  funext L t sp w
  simp only [getChF, Lay.getCh]
  rw [show getR t (Nat.add (Nat.mul w 8) sp) (Nat.add (Nat.mul w 8) sp) = _ from getR_eq t 0 _]
  cases t.get 0 (Nat.add (Nat.mul w 8) sp) <;> rfl
def byteAtF (L : Lay) (t : Tr) (sp off : Nat) : T := (getChF L t sp (Nat.div off 4)).nth (Nat.mod off 4)
def rdGF (L : Lay) (t : Tr) (sp : Nat) (n : Nat) : Nat → List T :=
  @Nat.rec (fun _ => Nat → List T) (fun _ => []) (fun _ ih off => byteAtF L t sp off :: ih (Nat.add off 1)) n
theorem rdGF_eq (L t sp) : ∀ n off, rdGF L t sp n off = L.rdG t sp n off
  | 0, _ => rfl
  | n+1, off => by
    show byteAtF L t sp off :: rdGF L t sp n (Nat.add off 1) = L.byteAt t sp off :: L.rdG t sp n (Nat.add off 1)
    rw [rdGF_eq L t sp n, byteAtF, Lay.byteAt, getChF_eq]
def rdNF (L : Lay) (t : Tr) (sp n off : Nat) : List T :=
  match n with
  | 1 => [byteAtF L t sp off]
  | n => bif Nat.beq (Nat.mod off 4) 0 then
    match n with
    | 4 => match getChF L t sp (Nat.div off 4) with | ⟨a, b, e, d⟩ => [a, b, e, d]
    | 8 => match getChF L t sp (Nat.div off 4), getChF L t sp (Nat.add (Nat.div off 4) 1) with
      | ⟨a, b, e, d⟩, ⟨a', b', e', d'⟩ => [a, b, e, d, a', b', e', d']
    | n => rdGF L t sp n off
    else rdGF L t sp n off
theorem rdNF_eq : rdNF = Lay.rdN := by
  funext L t sp n off
  unfold rdNF Lay.rdN
  split
  · cases Nat.beq (Nat.mod off 4) 0 <;> simp only [Bool.cond_true, Bool.cond_false, Lay.rdG, byteAtF, Lay.byteAt, getChF_eq]
  · simp only [getChF_eq, funext fun n => funext fun off => rdGF_eq L t sp n off]
    cases Nat.beq (Nat.mod off 4) 0
    · rfl
    · simp only [Bool.cond_true]; split <;> first | rfl | (split <;> first | rfl | (exfalso; rename_i h _ _ _ _; exact h _ _ _ _ rfl) | (exfalso; rename_i h _ _ _ _ _ _ _ _; exact h _ _ _ _ _ _ _ _ rfl) | (rename_i h; exact (h _ _ _ _ rfl).elim) | (rename_i h; exact (h _ _ _ _ _ _ _ _ rfl).elim) | simp_all)
def setF (t : Tr) (k : Nat) (x : Ch) : Tr := setR t 0 k k x
theorem setF_eq (t k x) : setF t k x = t.set 0 k x := setR_eq t 0 k x
def setBF (L : Lay) (t : Tr) (sp off : Nat) (b : T) : Tr :=
  setF t (Nat.add (Nat.mul (Nat.div off 4) 8) sp) ((getChF L t sp (Nat.div off 4)).upd (Nat.mod off 4) b)
theorem setBF_eq : setBF = Lay.setB := by funext L t sp off b; simp only [setBF, Lay.setB, setF_eq, getChF_eq]
def wrGF (L : Lay) (sp : Nat) (l : List T) : Tr → Nat → Tr :=
  @List.rec T (fun _ => Tr → Nat → Tr) (fun t _ => t) (fun b _ ih t off => ih (setBF L t sp off b) (Nat.add off 1)) l
theorem wrGF_eq (L sp) : ∀ l t off, wrGF L sp l t off = L.wrG t sp l off
  | [], _, _ => rfl
  | b :: r, t, off => by
    show wrGF L sp r (setBF L t sp off b) (Nat.add off 1) = L.wrG (L.setB t sp off b) sp r (Nat.add off 1)
    rw [wrGF_eq L sp r, setBF_eq]
def wrNF (L : Lay) (t : Tr) (sp : Nat) (l : List T) (off : Nat) : Tr :=
  match l with
  | [b] => setBF L t sp off b
  | l => bif Nat.beq (Nat.mod off 4) 0 then
    match l with
    | [a, b, e, d] => setF t (Nat.add (Nat.mul (Nat.div off 4) 8) sp) ⟨a, b, e, d⟩
    | [a, b, e, d, a', b', e', d'] =>
      setF (setF t (Nat.add (Nat.mul (Nat.div off 4) 8) sp) ⟨a, b, e, d⟩) (Nat.add (Nat.mul (Nat.add (Nat.div off 4) 1) 8) sp) ⟨a', b', e', d'⟩
    | l => wrGF L sp l t off
    else wrGF L sp l t off
theorem wrNF_eq : wrNF = Lay.wrN := by
  funext L t sp l off
  unfold wrNF Lay.wrN
  simp only [setF_eq, wrGF_eq, setBF_eq]
  cases Nat.beq (Nat.mod off 4) 0 <;>
    rcases l with _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, _ | ⟨x7, _ | ⟨x8, _ | ⟨x9, r⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> rfl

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

/-! Take a value from the stack, by the recursors: a `match` on some of the constructors costs the
    kernel three times as much. -/
def popV (l : List SV) (k : SV → List SV → Tree α) : Tree α :=
  @List.rec SV (fun _ => Tree α) (.bad 5 (c 0)) (fun x r _ => k x r) l
def pop32 (l : List SV) (k : T → List SV → Tree α) : Tree α :=
  @List.rec SV (fun _ => Tree α) (.bad 5 (c 0)) (fun x r _ =>
    @SV.rec (fun _ => Tree α) (fun t => k t r) (fun _ => .bad 5 (c 0)) (fun _ => .bad 5 (c 0)) (fun _ => .bad 5 (c 0)) x) l
def pop64 (l : List SV) (k : T → List SV → Tree α) : Tree α :=
  @List.rec SV (fun _ => Tree α) (.bad 5 (c 0)) (fun x r _ =>
    @SV.rec (fun _ => Tree α) (fun _ => .bad 5 (c 0)) (fun t => k t r) (fun _ => .bad 5 (c 0)) (fun _ => .bad 5 (c 0)) x) l
/-- go on at the place that an address resolves to -/
def atP (r : Option (Nat × Nat)) (a : T) (k : Nat → Nat → Tree α) : Tree α :=
  @Option.rec (Nat × Nat) (fun _ => Tree α) (.bad 2 a) (fun p => @Prod.rec Nat Nat (fun _ => Tree α) k p) r

def b32C (f : T → T → T) : Clo α := ⟨fun stk loc glo mem dec k _ =>
  pop32 stk fun b stk => pop32 stk fun a stk => k (.i32 (f a b) :: stk) loc glo mem dec⟩
def b64C (f : T → T → T) : Clo α := ⟨fun stk loc glo mem dec k _ =>
  pop64 stk fun b stk => pop64 stk fun a stk => k (.i64 (f a b) :: stk) loc glo mem dec⟩
def u32C (f : T → SV) : Clo α := ⟨fun stk loc glo mem dec k _ => pop32 stk fun a stk => k (f a :: stk) loc glo mem dec⟩
def u64C (f : T → SV) : Clo α := ⟨fun stk loc glo mem dec k _ => pop64 stk fun a stk => k (f a :: stk) loc glo mem dec⟩
def r64C (f : T → T → T) : Clo α := ⟨fun stk loc glo mem dec k _ =>
  pop64 stk fun b stk => pop64 stk fun a stk => k (.i32 (f a b) :: stk) loc glo mem dec⟩
def cstC (x : SV) : Clo α := ⟨fun stk loc glo mem dec k _ => k (x :: stk) loc glo mem dec⟩

/-- any plain instruction, by the slow executor -/
def slowC (i : Instr) (C : Cfg) (call : Cal α) : Clo α :=
  ⟨fun stk loc glo mem dec k kx => splain i C call ⟨stk, loc, glo, mem, dec⟩ (J k kx)⟩

def ldC (L : Lay) (n off : Nat) (f : T → SV) : Clo α := ⟨fun stk loc glo mem dec k _ =>
  pop32 stk fun a stk => @Option.rec (Nat × Nat) (fun _ => Tree α)
    (match L.tabAt mem a off n with
      | some (x, y) => k (f (fuse (Lay.tabB x y n 0)) :: stk) loc glo mem dec
      | none => match L.tabG mem a off n with
        | some (x, y, b) => .br (.r32 .leU x (.c b)) (k (f (fuse (Lay.tabB x y n 0)) :: stk) loc glo mem dec) (.bad 12 a)
        | none => .bad 2 a)
    (fun p => @Prod.rec Nat Nat (fun _ => Tree α) (fun sp o => k (f (fuse (rdNF L mem sp n o)) :: stk) loc glo mem dec) p) (resolve L a off n)⟩
def st32C (L : Lay) (n off : Nat) : Clo α := ⟨fun stk loc glo mem dec k _ =>
  pop32 stk fun x stk => pop32 stk fun a stk => atP (resolve L a off n) a fun sp o => k stk loc glo (wrNF L mem sp (bys n x) o) dec⟩
def st64C (L : Lay) (n off : Nat) : Clo α := ⟨fun stk loc glo mem dec k _ =>
  pop64 stk fun x stk => pop32 stk fun a stk => atP (resolve L a off n) a fun sp o => k stk loc glo (wrNF L mem sp (bys n x) o) dec⟩

def plC (i : Instr) (C : Cfg) (call : Cal α) : Clo α :=
  match i with
  | .localGet i => ⟨fun stk loc glo mem dec k _ =>
      @Option.rec SV (fun _ => Tree α) (.bad 5 (c 0)) (fun x => k (x :: stk) loc glo mem dec) (getL loc i)⟩
  | .localSet i => ⟨fun stk loc glo mem dec k _ => popV stk fun x stk => k stk (setL loc i x) glo mem dec⟩
  | .localTee i => ⟨fun stk loc glo mem dec k _ => popV stk fun x stk => k (x :: stk) (setL loc i x) glo mem dec⟩
  | .drop => ⟨fun stk loc glo mem dec k _ => popV stk fun _ stk => k stk loc glo mem dec⟩
  | .br l => ⟨fun stk loc glo mem dec _ kx => kx (.br l ⟨stk, loc, glo, mem, dec⟩)⟩
  | .ret => ⟨fun stk loc glo mem dec _ kx => kx (.ret ⟨stk, loc, glo, mem, dec⟩)⟩
  | .brIf l => ⟨fun stk loc glo mem dec k kx => pop32 stk fun q stk =>
      branchC C q stk loc glo mem dec (fun d => kx (.br l ⟨stk, loc, glo, mem, d⟩)) (fun d => k stk loc glo mem d)⟩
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
          | (simp only [plC, splain, ldC, ldSize, ldVal, rdNF_eq]
             simp only [pop32]
             generalize resolve C.L a off _ = r
             cases r with
             | some r => rfl
             | none => cases C.L.tabAt mem a off _ <;> first | rfl | (cases C.L.tabG mem a off _ <;> rfl)))
  | store op al off =>
    cases op <;> first
      | rfl
      | (rcases stk with _ | ⟨(b | b | b | b), _ | ⟨(a | a | a | a), stk⟩⟩ <;> first
          | rfl
          | (simp only [plC, splain, st32C, st64C, stBytes, length_bys, wrNF_eq]
             simp only [pop32, pop64]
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
  sinvF C F f (argsOf C.L.fix ps 0 0) (gloOf C.L.glo C.m) .nil d fun rs glo mem _ =>
    .done ⟨rs, regsOf C.L mem 0 C.L.lens, glo, ownW (mem.keys [])⟩
theorem runF_eq (C : Cfg) (ps : List PK) (F f : Nat) (d : Dec) : runF C ps F f d = runC C ps F f d := by
  unfold runF runC; rw [sinvF_eq]
theorem runC_eq (C : Cfg) (ps : List PK) (F f : Nat) (d : Dec) : runC C ps F f d = runF C ps F f d := (runF_eq ..).symm
end Wasm2Lean.Contract
