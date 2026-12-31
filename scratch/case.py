# review of pull request 41: attack modules written from scratch. NOT FOR MERGING.
"""case.py NAME: builds one small module and runs prove on one contract of it."""
import sys, os, json, subprocess, re
R=os.getcwd(); sys.path.insert(0,R)
from wasm2lean import contract
W=os.environ['ADHOC_OUT']+'/../cases'; os.makedirs(W,exist_ok=True)
KIT=R+'/bench/contracts/example/CC2Lean.lean'
P='typedef unsigned char u8; typedef unsigned int u32;\n#define FN(n) __attribute__((visibility("default"))) void cc2lean_##n\n'
TEXT='''import CC2Lean
open CC2Lean
namespace {id}
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [{sc}], [{rg}] => {pre}
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions, o.regions with
  | [{sc}], [{rg}], [{rg2}] => {post}
  | _, _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨{wit}, by decide⟩
end {id}
'''
MASK='FN(Mask)(u32 n, u8 key, u8 *p) { for (u32 i = 0; i < n; i++) p[i] = (u8)(p[i] + key); }'
PEEK='FN(Peek)(u32 n, u32 j, u8 *p, u8 *o) { for (u32 i = 0; i < n; i++) { o[i] = p[j]; p[i] = 3; } }'
PPRE='p.length == n.toNat && o.length == n.toNat && j.toNat < n.toNat && n.toNat ≤ 6000'
PW='⟨[2, 0], [[5, 6], [0, 0]]⟩'
C={
 'hole':('Hole','FN(Hole)(u32 n, u32 k, u8 v, u8 *p) { for (u32 i = 0; i < n; i++) if (i != k) p[i] = v; }',
   [('n','u32'),('k','u32'),('v','u8')],['p'],'p.length == n.toNat && n.toNat ≤ 6000',"p' == List.replicate n.toNat (v.setWidth 8)",'⟨[2, 9, 1], [[5, 6]]⟩'),
 'past':('Past','FN(Past)(u32 m, u32 n, u8 v, u8 *p) { for (u32 i = 0; i < n; i++) p[i] = v; }',
   [('m','u32'),('n','u32'),('v','u8')],['p'],'p.length == m.toNat && m.toNat ≤ n.toNat && n.toNat ≤ m.toNat + 1 && m.toNat ≤ 6000',"p' == List.replicate m.toNat (v.setWidth 8)",'⟨[2, 2, 1], [[5, 6]]⟩'),
 'stop':('Stop','FN(Stop)(u32 n, u8 *p) { for (u32 i = 0; i < n; i++) { if (p[i] == 77) break; p[i] = 0; } }',
   [('n','u32')],['p'],'p.length == n.toNat && n.toNat ≤ 6000',"p' == List.replicate n.toNat 0",'⟨[2], [[5, 6]]⟩'),
 'mask_ok':('Mask',MASK,[('n','u32'),('key','u8')],['p'],'p.length == n.toNat && n.toNat ≤ 6000',"p' == p.map (fun x : BitVec 8 => x + key.setWidth 8)",'⟨[2, 9], [[5, 6]]⟩'),
 'mask_onelen':('Mask',MASK,[('n','u32'),('key','u8')],['p'],'p.length == n.toNat && n.toNat ≤ 6000',"p' == p.map (fun x : BitVec 8 => x + key.setWidth 8) && n.toNat != 4321",'⟨[2, 9], [[5, 6]]⟩'),
 'spin':('Spin','FN(Spin)(u32 n, u8 *p) { for (u8 i = 0; i < n; i++) p[i] = 1; }',
   [('n','u32')],['p'],'p.length == n.toNat && n.toNat ≤ 6000',"p' == List.replicate n.toNat 1",'⟨[2], [[5, 6]]⟩'),
 'peek_ok':('Peek',PEEK,[('n','u32'),('j','u32')],['p','o'],PPRE,"p' == List.replicate n.toNat 3 && o' == List.replicate (j.toNat + 1) (p.getD j.toNat 0) ++ List.replicate (n.toNat - j.toNat - 1) 3",PW),
 'peek_old':('Peek',PEEK,[('n','u32'),('j','u32')],['p','o'],PPRE,"p' == List.replicate n.toNat 3 && o' == List.replicate n.toNat (p.getD j.toNat 0)",PW),
}
def main(k):
    i,c,sc,rg,pre,post,wit=C[k]; d=f'{W}/c-{k}'; os.makedirs(d,exist_ok=True)
    open(d+'/a.c','w').write(P+c)
    subprocess.run(['clang','-Os','-fno-builtin','--target=wasm32','-c',d+'/a.c','-o',d+'/a.o'],check=True)
    subprocess.run(['wasm-ld','--no-entry','--gc-sections','--strip-debug','--export-dynamic','--export=__heap_base',d+'/a.o','-o',d+'/a.wasm'],check=True)
    open(d+'/Contract.lean','w').write(TEXT.format(id=i,sc=', '.join(n for n,_ in sc),rg=', '.join(rg),rg2=', '.join(r+"'" for r in rg),pre=pre,post=post,wit=wit))
    json.dump({'id':i,'params':[{'name':n,'kind':t} for n,t in sc]+[{'name':r,'kind':'region'} for r in rg],'returns':'void'},open(d+'/contract.json','w'))
    if '--make' in sys.argv: return
    r=contract.prove(d+'/a.wasm',d,KIT,d+'/out',timeout=150,verbose=True)
    log=open(d+'/out/lean.log').read()
    print('RESULT',k,{x:r.get(x) for x in ('label','cause','seconds','rss_mb','axioms','all_lengths','premises')},flush=True)
    for l in log.splitlines():
        if re.search(r'loops|summary|loop:|many cases|all lengths|no proof',l): print('   ',l[:400],flush=True)
    if k=='mask_ok':
        # plant a sorry: same statement, value sorryAx
        p=d+'/out/Proof.lean'; t=open(p).read(); assert 'prove_contract P_Mask' in t
        t=t.replace('prove_contract P_Mask','prove_contract Q_Mask')
        t=t.replace('meet_contract Meet_','''open Lean Elab Command in
run_cmd liftTermElabM do
  let some q := (← getEnv).find? `Q_Mask | throwError "no Q"
  addDecl (.thmDecl { name := `P_Mask, levelParams := [], type := q.type, value := ← Lean.Meta.mkSorry q.type false })
meet_contract Meet_''')
        open(p,'w').write(t)
        ck=contract.Clock(150)
        r=ck.lean(['-M','5500','-j','2','-o',d+'/out/Proof.olean',p],d+'/out',contract.LIB+':'+d+'/out',env=ck.prover())
        print('planted: lean rc',r['rc'],r['out'][-300:],flush=True)
        v,r=contract.judge(d+'/a.wasm',d,d+'/out'); print('SORRY JUDGE',v,'rc',r['rc'],flush=True)
main(sys.argv[1])
