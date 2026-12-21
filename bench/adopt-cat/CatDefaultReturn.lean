/- Compose the observed Rust shutdown with the actual first-thread entry.
   All reads below are on the main result or on the allocator result.
   No intermediate flush result, tag, or shutdown outcome is assumed. -/
import CatEntry
import CatRuntimeShutdown
import CatRuntimeEmptyFlush
import CatThreadBootstrap

open Wasm2Lean Wasm2Lean.Wasi CatThreadBootstrap CatStartupPrefix
namespace CatDefaultReturn
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

/-- Actual post-main invariants for a live, empty buffered writer. -/
structure Writer (m : Mem) (capacity ptr : BitVec 32) : Prop where
  fit : 1623769 ≤ m.size
  flag : m.load8 1623768 = some 0#8
  ready : m.load8 1623728 = some 3#8
  tid : m.load64 1623752 = some 1#64
  owner : m.load64 1623688 = some 0#64
  unlocked : m.load8 1623700 = some 0#8
  count : m.load32 1623704 = some 0#32
  noTag : m.load8 1623720 = some 0#8
  empty : m.load32 1623716 = some 0#32
  cap : m.load32 1623708 = some capacity
  allocated : capacity ≠ 0#32
  buffer : m.load32 1623712 = some ptr

def beforeFree (m : Mem) : Mem :=
  let arg := writeBytes m 1048575 [1]
  let mark := writeBytes arg 1623768 [2]
  let clear := writeBytes mark 1048575 [0]
  let scratch := writeBytes clear 1048551 [0]
  let lock := writeBytes scratch 1623700 [1]
  let own := oneStore lock 1623688
  let reader := word own 1623696 1#32
  let borrow := word reader 1623704 4294967295#32
  writeBytes borrow 1048552 [255]

def reset (m : Mem) : Mem := writeBytes m 1623708 [0,0,0,0,1,0,0,0]

def finished (md : Mem) : Mem :=
  let counter := word (reset md) 1623704 0#32
  let readers := word counter 1623696 0#32
  let tag := writeBytes readers 1623720 [0]
  let spare := word tag 1623716 0#32
  let owner := writeBytes spare 1623688 (List.replicate 8 0)
  let unlocked := writeBytes owner 1623700 [0]
  writeBytes unlocked 1623768 [3]

theorem reset_store (m : Mem) (fit : 1623716 ≤ m.size) :
    m.store64 1623708 4294967296#64 = some (reset m) := by
  rw [Mem.store64_eq]
  simp only [Mem.store64Impl, show 1623708 + 8 ≤ m.size from fit, ↓reduceIte, Option.some.injEq]
  rfl

/-- The only guest call left in shutdown is the deallocation itself.
    Its result must preserve two live borrow words; its world, globals and
    memory size are obtained from the generated effect theorem. -/
theorem shutdown {σ : Type} (host : Host σ) (noLinked : host.indirect = none)
    (fuel : Nat) (m : Mem) (w : World σ) (cap ptr : BitVec 32) (st : Store σ)
    (r : Writer m cap ptr)
    (release : Coreutils.f816 host (fuel+1) (beforeFree m) w 1048544#32 0#32 ptr = .ok [] st)
    (counter : st.mem.load32 1623704 = some 4294967295#32)
    (readers : st.mem.load32 1623696 = some 1#32) :
    Coreutils.f127 host (fuel+2) (writeBytes m 1048575 [1]) w 1048560#32 0#32 1048575#32 =
      .ok [] ⟨finished st.mem, [.i32 1048560#32, .i32 0#32], w⟩ := by
  obtain ⟨hw, hg, hs⟩ := CatRuntimeShutdown.successful_release_frame host noLinked
    (fuel+1) (beforeFree m) w 0#32 ptr st release
  have same : st = ⟨st.mem, [.i32 1048544#32, .i32 0#32], w⟩ := by rw [← hw, ← hg]
  rw [same] at release
  have fit := r.fit
  have freeFit : 1623769 ≤ st.mem.size := by
    rw [hs]
    simpa only [beforeFree, oneStore, size_word, size_writeBytes] using fit
  let a := writeBytes m 1048575 [1]
  let b := writeBytes a 1623768 [2]
  let c := writeBytes b 1048575 [0]
  let d := writeBytes c 1048551 [0]
  let e := writeBytes d 1623700 [1]
  let f := oneStore e 1623688
  let g := word f 1623696 1#32
  let h := word g 1623704 4294967295#32
  let i := writeBytes h 1048552 [255]
  let j := reset st.mem
  let k := word j 1623704 0#32
  let l := word k 1623696 0#32
  let n := writeBytes l 1623720 [0]
  let o := word n 1623716 0#32
  let p := writeBytes o 1623688 (List.replicate 8 0)
  let q := writeBytes p 1623700 [0]
  have sizeH : 1048553 ≤ h.size := by
    simp only [h,g,f,e,d,c,b,a,oneStore,size_word,size_writeBytes]; omega
  have empty : h.load32 1623716 = some 0#32 := by
    simp (disch := decide) only [h,g,f,e,d,c,b,a,word,oneStore,load32_after_away,r.empty]
  have flush := CatRuntimeEmptyFlush.empty_flush host fuel h w 0#32 empty sizeH
  have tag := CatRuntimeEmptyFlush.empty_result_tag h sizeH
  refine CatRuntimeShutdown.shutdown_via_empty_flush_and_release host (fuel+1)
    a b c d e f g h i st.mem j k l n o p q (finished st.mem) w 0#32 cap ptr
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ flush tag ?_ r.allocated ?_ release
    (reset_store _ (by omega)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact (load8_after_away _ _ _ _ (Or.inr (by decide))).trans r.flag
  · exact byte_store_matches a 1623768 2#8 (by simp only [a,size_writeBytes]; omega)
  · rw [show b.load8 1048575 = a.load8 1048575 from
      load8_after_away _ _ _ _ (Or.inl (by decide))]
    exact load8_written m 1048575 1 (by omega)
  · exact byte_store_matches b 1048575 0#8 (by simp only [b,a,size_writeBytes]; omega)
  · exact byte_store_matches c 1048551 0#8 (by simp only [c,b,a,size_writeBytes]; omega)
  · simp (disch := decide) only [d,c,b,a,load8_after_away,r.ready]
  · simp (disch := decide) only [d,c,b,a,load64_after_away,r.tid]
  · simp (disch := decide) only [d,c,b,a,load64_after_away,r.owner]
  · simp (disch := decide) only [d,c,b,a,load8_after_away,r.unlocked]
  · exact byte_store_matches d 1623700 1#8 (by simp only [d,c,b,a,size_writeBytes]; omega)
  · exact one_store e 1623688 (by simp only [e,d,c,b,a,size_writeBytes]; omega)
  · exact wordStore f 1623696 _ (by simp only [f,e,d,c,b,a,oneStore,size_writeBytes]; omega)
  · simp (disch := decide) only [g,f,e,d,c,b,a,word,oneStore,load32_after_away,r.count]
  · exact wordStore g 1623704 _ (by simp only [g,f,e,d,c,b,a,oneStore,size_word,size_writeBytes]; omega)
  · simp (disch := decide) only [h,g,f,e,d,c,b,a,word,oneStore,load8_after_away,r.noTag]
  · simp (disch := decide) only [i,h,g,f,e,d,c,b,a,word,oneStore,load32_after_away,r.cap]
  · simp (disch := decide) only [i,h,g,f,e,d,c,b,a,word,oneStore,load32_after_away,r.buffer]
  · simp (disch := decide) only [j,reset,load32_after_away,counter]
  · exact wordStore j 1623704 _ (by simp only [j,reset,size_writeBytes]; omega)
  · simp (disch := decide) only [k,j,word,reset,load32_after_away,readers]
  · exact wordStore k 1623696 _ (by simp only [k,j,reset,size_word,size_writeBytes]; omega)
  · exact byte_store_matches l 1623720 0#8 (by simp only [l,k,j,reset,size_word,size_writeBytes]; omega)
  · exact wordStore n 1623716 _ (by simp only [n,l,k,j,reset,size_word,size_writeBytes]; omega)
  · exact cache_zero_matches o 1623688 (by simp only [o,n,l,k,j,reset,size_word,size_writeBytes]; omega)
  · exact byte_store_matches p 1623700 0#8 (by simp only [p,o,n,l,k,j,reset,size_word,size_writeBytes]; omega)
  · exact byte_store_matches q 1623768 3#8 (by simp only [q,p,o,n,l,k,j,reset,size_word,size_writeBytes]; omega)

#print axioms shutdown

/-- From the exact canonical initial memory and empty trace to a normal root
    return. This reduces the outstanding call contracts to coreutils main
    (f99), with its writer layout, and buffer deallocation (f816). It does
    not establish the main result or its stdin/stdout behavior. -/
theorem root_after_main (strict : Bool) (nan : NanChoice) (fuel : Nat)
    (stdin : List UInt8) (mf : Mem) (wf : World State) (cap ptr : BitVec 32)
    (st : Store State)
    (main : let m := initAlloc (initGuarded (Coreutils.module.initStore (catInitial stdin)).mem)
      Coreutils.f99 (Wasi.host Coreutils.module nan strict) (fuel+1)
        (mainThreadMem m) ⟨catInitial stdin, []⟩ 1048560#32 0#32 =
        .ok [.i32 0#32] ⟨mf, [.i32 1048560#32, .i32 0#32], wf⟩)
    (writer : Writer mf cap ptr)
    (release : Coreutils.f816 (Wasi.host Coreutils.module nan strict) (fuel+1)
      (beforeFree mf) wf 1048544#32 0#32 ptr = .ok [] st)
    (counter : st.mem.load32 1623704 = some 4294967295#32)
    (readers : st.mem.load32 1623696 = some 1#32) :
    Coreutils.f16 (Wasi.host Coreutils.module nan strict) (fuel+4)
      (Coreutils.module.initStore (catInitial stdin)).mem ⟨catInitial stdin, []⟩ 1048576#32 0#32 =
      .ok [] ⟨finished st.mem, [.i32 1048576#32, .i32 0#32], wf⟩ := by
  refine exact_root_conditional_default_shutdown strict nan (fuel+1) stdin mf (finished st.mem)
    wf ?_ writer.flag (by have := writer.fit; omega) ?_
  · exact CatEntry.trampoline_main strict nan (fuel+1) _ _ _ _ _ _ _ _ _ main
  · exact shutdown _ rfl fuel mf wf cap ptr st writer release counter readers

#print axioms root_after_main
end CatDefaultReturn
