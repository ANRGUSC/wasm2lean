#!/usr/bin/env python3
"""Measure 3 of the scorecard: does the Lean model of Wasm agree with Node on the 200 frozen samples?

python3 bench/contracts/agree.py COHORT_DIR WASM_DIR OUT_DIR [--json agree.json] [ID ...]
Each sample runs in a fresh Node instance and in `invoke` on the module decoded from the same file, with the same
addresses.  Result (or trap) and all region bytes afterwards must be equal."""
import argparse, json, os, struct, sys
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..'))
from wasm2lean import counterexample as cx
from wasm2lean.check import run_lean, LIB
from wasm2lean.contract import WIDTH, exports

BATCH = '''
def nums (s : String) : Array Nat := ((s.splitOn " ").filterMap (·.toNat?)).toArray
partial def regions (k : Nat) (a : Array Nat) (p : Nat) : List (List Nat) := match k with
  | 0 => []
  | k+1 => let n := a[p]!; ((List.range n).map fun i => a[p+1+i]!) :: regions k a (p+1+n)
def main : IO Unit := do
  let some m := decode ((← IO.FS.readBinFile "%(wasm)s").toList.map (·.toNat)) | IO.println "no decode"
  let segs : List (Nat × List Nat) := m.datas.filterMap fun d => match d.mode with
    | .active _ (.cons (.i32Const o) .nil) => some (o.toNat, d.bytes)
    | _ => none
  let mut out := ""
  for line in ← IO.FS.lines "in.txt" do
    if line == "" then continue
    let x := nums line
    let rs := regions %(nr)d x %(ns)d
    let mut p := %(p)d
    let mut at_ : List Nat := []
    for r in rs do
      at_ := at_ ++ [p]
      p := (p + r.length + 31) / 16 * 16
    let regs := at_.zip rs
    let mut a := ByteArray.mk (Array.replicate (max ((p + 65535) / 65536 * 65536) (65536 * %(pages)d)) 0)
    for (o, bs) in segs ++ regs do
      let mut i := o
      for b in bs do
        a := a.set! i (UInt8.ofNat b)
        i := i + 1
    let st0 : Store Unit := ⟨⟨a, 65536⟩, globals0 m, ⟨(), []⟩⟩
    let l := match invoke trapHost 100000000 m %(f)d (callArgs %(pk)s ((List.range %(ns)d).map fun j => BitVec.ofNat 64 x[j]!) (at_.map (BitVec.ofNat 32))) st0 with
      | .ok vs st => match retVal (%(ret)s) vs with
        | some r => "R " ++ toString r.toNat ++ " " ++ " ".intercalate (regs.map fun (o, bs) => " ".intercalate (toString bs.length :: (List.range bs.length).map fun i => toString (st.mem.byte (o+i)).toNat))
        | none => "no result"
      | _ => "T"
    out := out ++ l ++ "\\n"
  IO.FS.writeFile "model.txt" out
#eval main
'''


def samples(path, widths, nr):
    b, i, r = open(path, 'rb').read(), 0, []
    while i < len(b):
        s = list(struct.unpack_from('<%dQ' % len(widths), b, i)); i += 8 * len(widths)
        g = []
        for _ in range(nr):
            n = struct.unpack_from('<I', b, i)[0]; g.append(b[i + 4:i + 4 + n]); i += 4 + n
        r.append((s, g))
    return r


def one(coh, wasm, out, i):
    cdir = os.path.join(coh, 'contracts', 'dev', i)
    c = json.load(open(os.path.join(cdir, 'contract.json')))
    os.makedirs(out, exist_ok=True)
    path = LIB + ':' + out
    for src, o in ((os.path.join(coh, 'kit', 'lean', 'CC2Lean.lean'), 'CC2Lean'), (os.path.join(cdir, 'Contract.lean'), 'Contract')):
        run_lean(['-R', os.path.dirname(src), '-o', os.path.join(out, o + '.olean'), src], out, path, 120)
    kinds = [p['kind'] for p in c['params']]
    widths = [WIDTH[k] for k in kinds if k != 'region']
    nr = kinds.count('region')
    cs = samples(os.path.join(coh, 'samples', i + '.bin'), widths, nr)
    open(os.path.join(out, 'run.js'), 'w').write(cx.NODE)
    ref = cx.run_node(wasm, i, c['returns'], kinds, cs, out)
    ex, gl, _ = exports(open(wasm, 'rb').read())
    hb = gl[ex['__heap_base'][1]]
    text = cx.MODEL + BATCH % {
        'wasm': os.path.abspath(wasm), 'nr': nr, 'ns': len(widths), 'p': (hb + 15) & ~15, 'pages': cx.pages(wasm), 'f': ex['cc2lean_' + i][1],
        'pk': '[' + ', '.join('.reg' if k == 'region' else '.sc %d %s' % (WIDTH[k], 'true' if k[0] == 'i' else 'false') for k in kinds) + ']',
        'ret': 'none' if c['returns'] == 'void' else 'some %d' % WIDTH[c['returns']]}
    open(os.path.join(out, 'Agree.lean'), 'w').write(text)

    def model(part):
        with open(os.path.join(out, 'in.txt'), 'w') as f:
            for s, r in part:
                f.write(' '.join(map(str, list(s) + [v for x in r for v in [len(x), *x]])) + '\n')
        if os.path.exists(os.path.join(out, 'model.txt')):
            os.remove(os.path.join(out, 'model.txt'))
        r = run_lean(['-M', '5500', 'Agree.lean'], out, path, 300)
        if os.path.exists(os.path.join(out, 'model.txt')):
            return open(os.path.join(out, 'model.txt')).read().split('\n')[:len(part)]
        if len(part) == 1:
            return ['model: ' + (r['out'][-200:] or 'time limit')]
        h = (len(part) + 7) // 8          # too much memory for all of them in one process
        return [l for k in range(0, len(part), h) for l in model(part[k:k + h])]

    mod = model(cs)
    same = [ref[k].split() == mod[k].split() or (ref[k][:1] == 'T' and mod[k] == 'T') for k in range(len(cs))]
    lost = [k for k in range(len(cs)) if mod[k].startswith('model:')]          # no answer, not a different one
    diff = [k for k in range(len(cs)) if not same[k] and k not in lost]
    return len(cs), sum(same), ('no answer from the model (memory or time): %s ' % lost if lost else '') + ('DIFFERENT: %s' % diff if diff else '')


if __name__ == '__main__':
    ap = argparse.ArgumentParser()
    ap.add_argument('cohort'); ap.add_argument('wasm'); ap.add_argument('out'); ap.add_argument('ids', nargs='*'); ap.add_argument('--json')
    a = ap.parse_args()
    res = {}
    for i in a.ids or sorted(os.listdir(os.path.join(a.cohort, 'contracts', 'dev'))):
        n, k, err = one(os.path.abspath(a.cohort), os.path.abspath(os.path.join(a.wasm, i + '.wasm')), os.path.abspath(os.path.join(a.out, i)), i)
        res[i] = k
        print(i, k, 'of', n, err, flush=True)
    if a.json:
        json.dump(res, open(a.json, 'w'), indent=1)
