"""Look for an intended input on which a function breaks its contract.

The module runs in Node on sample inputs and on changes of them that favour boundary values.  Lean
evaluates the contract's own `pre` and `post` on every outcome.  An outcome with `pre` true and
`post` false is a counterexample; it is run a second time in a fresh Node instance and in the Lean
model of Wasm (`invoke` on the decoded bytes), and counts only if all three agree."""
import hashlib, importlib.util, json, os, random, re, shutil, subprocess
from . import contract
from .check import LIB
from .contract import WIDTH, exports

NODE = r'''
const fs=require('fs');const [,,wasm,fn,ret,inp,out]=process.argv;
const mod=new WebAssembly.Module(fs.readFileSync(wasm));const res=[];
for(const line of fs.readFileSync(inp,'utf8').split('\n')){if(!line)continue;
 const c=JSON.parse(line);const imp={};
 for(const i of WebAssembly.Module.imports(mod)){(imp[i.module]??={})[i.name]=()=>{throw new Error('import')};}
 const x=new WebAssembly.Instance(mod,imp).exports;const mem=x.memory;let p=(Number(x.__heap_base.value)+15)&~15;
 let need=p;for(const r of c.r)need+=r.length+32;const have=mem.buffer.byteLength;if(need>have)mem.grow(Math.ceil((need-have)/65536));
 const m=new Uint8Array(mem.buffer);const at=[];for(const r of c.r){m.set(r,p);at.push(p);p=(p+r.length+31)&~15;}
 let v=0n,trap='';try{let k=0,j=0;const a=c.k.map(t=>{if(t=='region')return at[k++];const b=BigInt(c.s[j++]);const w=+t.slice(1);
   if(w==64)return BigInt.asIntN(64,b);return t[0]=='i'?Number(BigInt.asIntN(w,b)):Number(BigInt.asIntN(32,b));});
  v=x[fn](...a);if(ret=='void')v=0n;else v=BigInt.asUintN(+ret.slice(1),BigInt(v));}catch(e){trap=String(e.message||e);}
 const n=new Uint8Array(mem.buffer);
 res.push(trap?'T '+trap:'R '+v+' '+c.r.map((r,i)=>r.length+' '+Array.from(n.slice(at[i],at[i]+r.length)).join(' ')).join(' '));}
fs.writeFileSync(out,res.join('\n')+'\n');'''

EVAL = '''import CC2Lean
import Contract
open CC2Lean
partial def regions (k : Nat) (a : Array Nat) (p : Nat) : List (List (BitVec 8)) := match k with
  | 0 => []
  | k+1 => let n := a[p]!; ((List.range n).map fun i => BitVec.ofNat 8 a[p+1+i]!) :: regions k a (p+1+n)
def nums (s : String) : Array Nat := ((s.splitOn " ").filterMap (·.toNat?)).toArray
def main : IO Unit := do
  let a ← IO.FS.lines "in.txt"
  let b ← if ← System.FilePath.pathExists "out.txt" then IO.FS.lines "out.txt" else pure #[]
  let only := b.isEmpty
  let mut pre := 0
  let mut bad := #[]
  let mut ok := ""
  for i in [0:if only then a.size else min a.size b.size] do
    if a[i]! == "" then continue
    let x := nums a[i]!
    let inp : In := ⟨(List.range %(ns)d).map fun j => BitVec.ofNat 64 x[j]!, regions %(nr)d x %(ns)d⟩
    unless %(c)s.contract.pre inp do
      ok := ok.push '0'
      continue
    ok := ok.push '1'
    pre := pre + 1
    if only then continue
    let good := if b[i]!.startsWith "R " then
        let y := nums b[i]!
        %(c)s.contract.post inp ⟨BitVec.ofNat 64 y[0]!, regions %(nr)d y 1⟩
      else false
    unless good do bad := bad.push i
  IO.FS.writeFile "pre.txt" ok
  IO.println s!"PRE {pre} BAD {bad.toList}"
#eval main
'''

MODEL = '''import Wasm2Lean
import Wasm2Lean.Run
import Wasm2Lean.Contract.Statement
import CC2Lean
import Contract
open Wasm2Lean Wasm2Lean.Contract
'''


def boundary(rng, w):
    b = [0, 1, 2, 3, 4, 7, 8, 15, 16, 31, 32, 63, 64, 127, 128, 255]
    e = rng.choice([w, w, w - 1, w - 1, w // 2, rng.randrange(1, w + 1)])
    return rng.choice([rng.choice(b), 2 ** e - 1, 2 ** e, 2 ** e + 1, 2 ** w - rng.choice(b + [1]), rng.randrange(2 ** w), rng.randrange(2 ** min(w, 10))]) % 2 ** w


def change(rng, case, kinds, pool):
    s, r = list(case[0]), [bytearray(x) for x in case[1]]
    for _ in range(rng.choice([1, 1, 2, 3])):
        if s and (not r or rng.random() < .4):
            k = rng.randrange(len(s))
            s[k] = boundary(rng, kinds[k]) if rng.random() < .8 else rng.choice(pool)[0][k]
        elif r:
            k = rng.randrange(len(r))
            x = r[k]
            if not x:
                continue
            y = rng.choice(pool)[1][k]
            op = rng.randrange(8)
            i = rng.randrange(len(x))
            if op == 0:
                x[i] = rng.choice([0, 1, 127, 128, 255, x[i] ^ 1 << rng.randrange(8), rng.randrange(256)])
            elif op == 1:
                x[i] = (x[i] + rng.choice([1, 255])) % 256
            elif op == 2 and y:          # a piece of another sample
                j = rng.randrange(len(y)); n = min(len(x) - i, len(y) - j, rng.randrange(1, 12)); x[i:i + n] = y[j:j + n]
            elif op == 3:                # move a piece inside
                j = rng.randrange(len(x)); n = min(len(x) - i, len(x) - j, rng.randrange(1, 12)); x[i:i + n] = bytes(x[j:j + n])
            elif op == 4:                # take out or put in one byte, same length
                if rng.random() < .5: x[i:] = x[i + 1:] + bytes([rng.randrange(256)])
                else: x[i:] = bytes([rng.randrange(256)]) + x[i:-1]
            elif op >= 6:                # a number of 2, 4 or 8 bytes near a power of two, in either byte order, over or between the bytes
                n = rng.choice([2, 4, 8])
                v = (2 ** rng.choice([0, 7, 8, 15, 16, 31, 32, 63, 64]) + rng.randrange(-4, 5)) % 256 ** n
                y = v.to_bytes(n, rng.choice(['big', 'little'])); m = len(x)
                x[i:i + (n if op == 6 else 0)] = y
                del x[m:]
            else:
                n = rng.randrange(1, 9); x[i:i + n] = bytes([rng.choice([0, 255, rng.randrange(256)])]) * min(n, len(x) - i)
    return s, [bytes(x) for x in r]


def sweep(pool):
    """the shortest samples first, each with every number near a power of two at every place"""
    seen = set()
    for s, r in sorted(pool, key=lambda x: sum(map(len, x[1]))):
        for k, x in enumerate(r):
            key = (tuple(s), k, x)
            if key in seen or len(x) > 32:
                continue
            seen.add(key)
            for i in range(len(x)):
                for n in (2, 4, 8):
                    if i + n > len(x):
                        break
                    for e in (7, 8, 15, 16, 31, 32, 63, 64):
                        for d in (-3, -2, -1, 0, 1, 2):
                            v = 2 ** e + d
                            if v < 256 ** n and (n == 2 or v >= 256 ** (n // 2) - 4):
                                for o in ('big', 'little'):
                                    yield s, r[:k] + [x[:i] + v.to_bytes(n, o) + x[i + n:]] + r[k + 1:]


def find(wasm, cdir, kit_lean, out, seconds=300, count=20000, seed=1, rounds=100, clock=None):
    """a row with label contradicted or inconclusive; None when the contract does not compile"""
    clock = clock or contract.Clock(seconds)
    left, t0 = clock.left, clock.left()
    c = json.load(open(os.path.join(cdir, 'contract.json')))
    ident = c['id']
    os.makedirs(out, exist_ok=True)
    path = LIB + ':' + out
    for src, o in ((kit_lean, 'CC2Lean'), (os.path.join(cdir, 'Contract.lean'), 'Contract')):
        r = clock.lean(['-R', os.path.dirname(src), '-o', os.path.join(out, o + '.olean'), src], out, path, 120)
        if r['timed_out']:
            return {'id': ident, 'label': 'inconclusive', 'cause': 'search: time limit'}
        if r['rc']:
            return None
    kinds = [p['kind'] for p in c['params']]
    widths = [WIDTH[k] for k in kinds if k != 'region']
    nr = kinds.count('region')
    pool = []
    sp = os.path.join(cdir, 'samples.py')
    if os.path.exists(sp):
        spec = importlib.util.spec_from_file_location('samples_' + ident, sp)
        m = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(m)
        for k in range(10):
            for s, r in m.samples(random.Random('%s:%d:%d' % (ident, seed, k))):
                pool.append(([x % 2 ** w for x, w in zip(s, widths)], [bytes(x) for x in r]))
    else:
        for n in range(0, 65):
            pool.append(([0] * len(widths), [bytes(n)] * nr))
    open(os.path.join(out, 'run.js'), 'w').write(NODE)
    open(os.path.join(out, 'Eval.lean'), 'w').write(EVAL % {'ns': len(widths), 'nr': nr, 'c': ident})
    tested = intended = 0
    seen = {}
    near = sweep(list(pool))
    for rd in range(rounds):
        rng = random.Random('%s:%d:%d' % (ident, seed, rd))
        cases = list(pool) if rd == 0 else [x for _, x in zip(range(count // 2), near)]
        while len(cases) < count:
            x = rng.choice(pool)
            for _ in range(rng.choice([1, 1, 2])):
                x = change(rng, x, widths, pool)
            cases.append(x)
        def write(cs):
            with open(os.path.join(out, 'in.txt'), 'w') as f:
                for s, r in cs:
                    f.write(' '.join(map(str, list(s) + [v for x in r for v in [len(x), *x]])) + '\n')
        if left() < 5:
            break
        # only intended inputs run: others may loop for hours
        write(cases)
        if os.path.exists(os.path.join(out, 'out.txt')):
            os.remove(os.path.join(out, 'out.txt'))
        tested += len(cases)
        r = clock.lean(['-M', '5500', 'Eval.lean'], out, path)
        if 'PRE' not in r['out']:
            return {'id': ident, 'label': 'inconclusive', 'cause': 'search: ' + (r['out'][-200:] or 'time limit')}
        cases = [x for x, q in zip(cases, open(os.path.join(out, 'pre.txt')).read()) if q == '1']
        if not cases:
            continue
        write(cases)
        try:
            got = run_node(wasm, ident, c['returns'], kinds, cases, out, limit=left())
        except subprocess.TimeoutExpired:
            return {'id': ident, 'label': 'inconclusive', 'cause': 'search: time limit in Node'}
        r = clock.lean(['-M', '5500', 'Eval.lean'], out, path)
        g = re.search(r'PRE (\d+) BAD \[(.*?)\]', r['out'], re.S)
        if not g:
            return {'id': ident, 'label': 'inconclusive', 'cause': 'search: ' + r['out'][-200:]}
        intended += int(g[1])
        bad = [int(x) for x in g[2].split(',') if x.strip()]
        # inputs with a new kind of outcome are changed further in the next rounds
        for x, g, q in zip(cases, got, open(os.path.join(out, 'pre.txt')).read()):
            if q == '0':
                continue
            k = (g.split(' ', 2)[:2], [i for i, (a, b) in enumerate(zip(' '.join(' '.join(map(str, [len(y), *y])) for y in x[1]).split(), g.split()[2:])) if a != b][:6])
            k = json.dumps(k)
            seen[k] = seen.get(k, 0) + 1
            if seen[k] <= 3 and rd > 0:
                pool.append(x)
        if bad:
            k = min(bad, key=lambda k: (sum(len(x) - x.count(0) for x in cases[k][1]), sum(cases[k][0])))
            s, r = cases[k]
            again = run_node(wasm, ident, c['returns'], kinds, [(s, r)], out, 'again', left())[0]
            first = open(os.path.join(out, 'out.txt')).read().split('\n')[k]
            model = run_model(wasm, ident, c['returns'], kinds, (s, r), out, path, clock)
            ok = again == first and model.get('out', '').split() == first.split() and not first.startswith('T')
            return {'id': ident, 'label': 'contradicted' if ok else 'inconclusive', 'tested': tested, 'intended': intended, 'violations': len(bad),
                    'counterexample': {'scalars': s, 'regions': [x.hex() for x in r], 'outcome': describe(first)},
                    'confirmed_by': ['node', 'Lean model'] if ok else [], 'cause': '' if ok else 'not confirmed: ' + model.get('out', '')[:200],
                    'seconds': round(t0 - left(), 1)}
    return {'id': ident, 'label': 'inconclusive', 'tested': tested, 'intended': intended, 'cause': 'no counterexample' if intended else 'search: no intended input was run', 'seconds': round(t0 - left(), 1)}


def given(ident):
    """the input for this contract in the JSON file that CC2LEAN_COUNTEREXAMPLES names ({id: {"scalars": [number, ...],
    "regions": [[byte, ...], ...]}}), or None"""
    p = os.environ.get('CC2LEAN_COUNTEREXAMPLES')
    if not p or not os.path.exists(p):
        return None
    e = json.load(open(p)).get(ident)
    if not isinstance(e, dict):
        return None
    return [int(x) for x in e.get('scalars', [])], [bytes(x) for x in e.get('regions', [])]


def contradict(wasm, cdir, kit_lean, out, seconds=300, count=20000, clock=None):
    """A counterexample with a Lean proof of the negation, in one time limit.  A given input (`given`) goes to Lean first and needs
    nothing else: the theorem is about the file and the contract.  Otherwise `find` searches, and what it found goes to Lean.
    The row is that of `find` with `lean_refuted`, `refute_seconds` and `refute_rss_mb`; None when the contract does not compile."""
    clock = clock or contract.Clock(seconds)
    ident = json.load(open(os.path.join(cdir, 'contract.json')))['id']
    inp, first = given(ident), None
    if inp:
        first = refute_given(wasm, cdir, kit_lean, out, ident, inp, clock)
        if first['lean_refuted']:
            return first
    row = search(wasm, cdir, kit_lean, out, count, clock)
    if row and row['label'] != 'contradicted' and first:
        row.update({k: first[k] for k in REFUTE if k in first}, input='given')
    return dict(row, **clock.fields()) if row else row


REFUTE = ('lean_refuted', 'refute_seconds', 'refute_rss_mb', 'refute_cause')


def sha256(wasm):
    with open(wasm, 'rb') as f:
        return hashlib.sha256(f.read()).hexdigest()      # the file that the theorem is about


def refute_given(wasm, cdir, kit_lean, out, ident, inp, clock):
    """the row of a function that Lean refutes from a given input, or the fields `REFUTE` with the cause"""
    r = contract.refute(wasm, cdir, kit_lean, os.path.join(out, 'refute'), inp, clock=clock)
    if r['lean_refuted']:
        r = dict(r, id=ident, label='contradicted', cause='', input='given', confirmed_by=['Lean proof'], sha256=sha256(wasm), **clock.fields())
        r['seconds'] = r['together']
    return r


def search(wasm, cdir, kit_lean, out, count, clock):
    """`find` with what is left on the clock, then the Lean proof for what it found with what is left after that"""
    with clock.stage('search'):
        try:
            row = find(wasm, cdir, kit_lean, out, count=count, clock=clock)
        except subprocess.TimeoutExpired:
            row = {'id': json.load(open(os.path.join(cdir, 'contract.json')))['id'], 'label': 'inconclusive', 'cause': 'search: time limit in Node'}
    if row and row['label'] == 'contradicted':
        ce = row['counterexample']
        row.update(contract.refute(wasm, cdir, kit_lean, os.path.join(out, 'refute'), (ce['scalars'], [bytes.fromhex(x) for x in ce['regions']]), clock=clock))
        row['input'] = 'search'
        if row['lean_refuted']:
            row['confirmed_by'] = row['confirmed_by'] + ['Lean proof']
    if row:
        row['seconds'] = clock.fields()['together']
        row['sha256'] = sha256(wasm)
    return row


def decide(wasm, cdir, kit_lean, out, limit=300, look=True, verbose=False, count=20000):
    """The row of one function: everything that is tried for it, in one time limit.
    An input that is known before the proof (`given`) goes to the refutation first: if it breaks the contract there is no proof to find.
    A proof is tried when there is no such input or Lean does not refute the contract from it, with all that is left.  If it fails, the
    search gets what the attempt left, and the refutation of what the search found gets what the search left.
    `stages` has the seconds of each, `together` their sum; `seconds` is the proof attempt with its check, or the sum when the
    contract is refuted."""
    clock = contract.Clock(limit)
    ident = json.load(open(os.path.join(cdir, 'contract.json')))['id']
    inp, first = given(ident), None
    if inp:
        first = refute_given(wasm, cdir, kit_lean, os.path.join(out, 'search'), ident, inp, clock)
        if first['lean_refuted']:
            return first
    row = contract.prove(wasm, cdir, kit_lean, out, verbose=verbose, clock=clock)
    if first:
        row.update({k: first[k] for k in REFUTE if k in first}, input='given')
    if row['label'] == 'inconclusive' and look:
        r = search(wasm, cdir, kit_lean, os.path.join(out, 'search'), count, clock) if clock.left() >= 5 else {'cause': 'search: no time left'}
        if r and r.get('label') == 'contradicted':
            row = dict(row, **r)
        elif r:
            row['search'] = {k: r.get(k) for k in ('tested', 'intended', 'cause')}
    return dict(row, **clock.fields())


def describe(line):
    if line.startswith('T'):
        return {'trap': line[2:]}
    n = [int(x) for x in line[2:].split()]
    p, rs = 1, []
    while p < len(n):
        rs.append(bytes(n[p + 1:p + 1 + n[p]]).hex())
        p += 1 + n[p]
    return {'ret': n[0], 'regions': rs}


def run_node(wasm, ident, ret, kinds, cases, out, tag='out', limit=300):
    inp, res = os.path.join(out, 'cases.jsonl'), os.path.join(out, tag + '.txt')
    with open(inp, 'w') as f:
        for s, r in cases:
            f.write(json.dumps({'k': kinds, 's': [str(x) for x in s], 'r': [list(x) for x in r]}) + '\n')
    subprocess.run([shutil.which('node') or 'node', os.path.join(out, 'run.js'), os.path.abspath(wasm), 'cc2lean_' + ident, ret, inp, res], check=True, timeout=limit)
    return open(res).read().split('\n')


def run_model(wasm, ident, ret, kinds, case, out, path, clock):
    """the same call in the Lean semantics, on the module decoded from the file"""
    ex, gl, _ = exports(open(wasm, 'rb').read())
    hb = gl[ex['__heap_base'][1]]
    p = (hb + 15) & ~15
    at = []
    for x in case[1]:
        at.append(p)
        p = (p + len(x) + 31) & ~15
    pk = '[' + ', '.join('.reg' if k == 'region' else '.sc %d %s' % (WIDTH[k], 'true' if k[0] == 'i' else 'false') for k in kinds) + ']'
    r = 'none' if ret == 'void' else 'some %d' % WIDTH[ret]
    regs = ', '.join('(%d, [%s])' % (a, ', '.join(map(str, x))) for a, x in zip(at, case[1]))
    text = MODEL + f'''
def main : IO Unit := do
  let some m := decode ((← IO.FS.readBinFile "{os.path.abspath(wasm)}").toList.map (·.toNat)) | IO.println "no decode"
  let regs : List (Nat × List Nat) := [{regs}]
  let segs : List (Nat × List Nat) := m.datas.filterMap fun d => match d.mode with
    | .active _ (.cons (.i32Const o) .nil) => some (o.toNat, d.bytes)
    | _ => none
  let top := {max(p, hb) + 65536 & ~65535}
  let mut a := ByteArray.mk (Array.replicate (max top (65536 * {pages(wasm)})) 0)
  for (o, bs) in segs ++ regs do
    let mut i := o
    for b in bs do
      a := a.set! i (UInt8.ofNat b)
      i := i + 1
  let st0 : Store Unit := ⟨⟨a, 65536⟩, globals0 m, ⟨(), []⟩⟩
  match invoke (trapHost) 100000000 m {ex['cc2lean_' + ident][1]} (callArgs {pk} [{', '.join('%d#64' % x for x in case[0])}] [{', '.join('%d#32' % x for x in at)}]) st0 with
  | .ok vs st =>
    match retVal ({r}) vs with
    | some r => IO.println ("OUT R " ++ toString r.toNat ++ " " ++ " ".intercalate (regs.map fun (o, bs) => " ".intercalate (toString bs.length :: (List.range bs.length).map fun i => toString (st.mem.byte (o+i)).toNat)))
    | none => IO.println "OUT no result"
  | _ => IO.println "OUT T"
#eval main
'''
    open(os.path.join(out, 'Model.lean'), 'w').write(text)
    r = clock.lean(['-M', '5500', 'Model.lean'], out, path, 200)
    g = re.search(r'OUT (.*)', r['out'])
    return {'out': g[1] if g else r['out'][-300:]}


def pages(wasm):
    from .contract import leb
    data = open(wasm, 'rb').read()
    i = 8
    while i < len(data):
        sid = data[i]
        n, i = leb(data, i + 1)
        if sid == 5:
            _, j = leb(data, i)
            return leb(data, j + 1)[0]
        i += n
    return 0
