#!/usr/bin/env python3
"""Differential test of the validator (lean/Wasm2Lean/Validate.lean) against `wasm-tools validate`.

    python3 bench/validate_fuzz.py --name NAME [--mutants N] [--seed S] [--max-size BYTES] [FILE.wasm ...]

Every seed module (default: every module of the benchmark corpora up to --max-size bytes and the
modules the official suite instantiates) must be accepted by both.  Then N mutants are made, each
from a seed by one to three changes that keep the section lengths right:

  op      an opcode byte of a function body replaced by another opcode of the same shape
  imm     a one-byte immediate or type byte moved to a nearby value
  byte    any byte outside the header replaced by a random one

and the two verdicts are compared.  Verdicts: `valid`; `rejected` (invalid or not decodable: the
two are not distinguished, tools differ on where malformed ends); `unknown` (the validator says
the module uses something it has no rules for: counted, not compared).

A disagreement is a bug on one side.  The mutants on which they disagree are kept in
bench/results/NAME/disagree/.
"""
import argparse, collections, glob, json, os, random, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
ROOT = os.path.dirname(os.path.abspath(__file__))
TOP = os.path.dirname(ROOT)
sys.path.insert(0, TOP)
from wasm2lean import wasmparse
WT = os.environ.get('WASM_TOOLS', 'wasm-tools')
SPEC = os.path.join(TOP, 'lean', '.lake', 'build', 'bin', 'w2lspec')
FEATURES = 'wasm2,tail-call,extended-const'     # what the rules cover

SHAPES = [list(range(0x45, 0xC5)),              # numeric, no immediate
          list(range(0x28, 0x3F)),              # loads and stores
          [0x20, 0x21, 0x22, 0x23, 0x24, 0x0C, 0x0D, 0x10],   # one index
          [0x1A, 0x1B, 0x00, 0x01, 0x0F, 0x0B], [0x41, 0x42], [0x02, 0x03, 0x04]]
SHAPE_OF = {b: s for s in SHAPES for b in s}


def code_spans(data):
    """(start, end) of the code section's contents and of the rest"""
    p, spans, rest = 8, [], []
    while p < len(data):
        sid = data[p]; q = p + 1; n = sh = 0
        while True:
            b = data[q]; q += 1; n |= (b & 127) << sh; sh += 7
            if b < 128:
                break
        if sid == 10:
            spans.append((q, q + n))
        elif sid != 0 and n:
            rest.append((q, q + n))
        p = q + n
    return spans, rest


def mutate(rng, data, spans):
    code, rest = spans
    d = bytearray(data); how = []
    for _ in range(rng.choice([1, 1, 1, 2, 3])):
        k = rng.random()
        a, b = rng.choice(code) if code and (k < .85 or not rest) else rng.choice(rest) if rest else (8, len(d))
        if k < .5 and code:
            for _ in range(50):
                i = rng.randrange(a, b)
                if d[i] in SHAPE_OF:
                    d[i] = rng.choice(SHAPE_OF[d[i]]); how.append('op'); break
        elif k < .92:
            for _ in range(50):
                i = rng.randrange(a, b)
                if d[i] < 0x20 or 0x6F <= d[i] < 0x80:
                    d[i] = (d[i] + rng.choice([-3, -2, -1, 1, 2, 3])) % 128; how.append('imm'); break
        else:
            i = rng.randrange(a, b); d[i] = rng.randrange(256); how.append('byte')
    return bytes(d), '+'.join(sorted(set(how)))


def lean_verdicts(paths, jobs):
    def one(chunk):
        p = subprocess.run([SPEC, '/dev/stdin'], input=''.join('validate %s\n' % x for x in chunk), text=True, capture_output=True)
        out = p.stdout.splitlines()
        if len(out) != len(chunk):
            raise SystemExit('runner answered %d of %d: %s' % (len(out), len(chunk), p.stderr[:400]))
        return out
    n = max(1, len(paths) // (jobs * 4) + 1)
    with ThreadPoolExecutor(jobs) as ex:
        return [v for c in ex.map(one, [paths[i:i + n] for i in range(0, len(paths), n)]) for v in c]


def tool_verdicts(paths, jobs):
    def one(p):
        r = subprocess.run([WT, 'validate', '--features=' + FEATURES, p], capture_output=True, text=True)
        return 'valid' if r.returncode == 0 else 'rejected ' + ' '.join(r.stderr.split())[:200]
    with ThreadPoolExecutor(jobs) as ex:
        return list(ex.map(one, paths))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('files', nargs='*'); ap.add_argument('--name', required=True)
    ap.add_argument('--mutants', type=int, default=20000); ap.add_argument('--seed', type=int, default=1)
    ap.add_argument('--max-size', type=int, default=6000); ap.add_argument('-j', type=int, default=2)
    a = ap.parse_args()
    out = os.path.join(ROOT, 'results', a.name); os.makedirs(os.path.join(out, 'disagree'), exist_ok=True)
    files = a.files or sorted(f for f in glob.glob(os.path.join(ROOT, 'build', '**', '*.wasm'), recursive=True))
    seen, seeds = set(), []
    for f in files:
        d = open(f, 'rb').read()
        if d not in seen and (a.files or len(d) <= a.max_size):
            seen.add(d); seeds.append((f, d))
    fv, tv = lean_verdicts([f for f, _ in seeds], a.j), tool_verdicts([f for f, _ in seeds], a.j)
    tally = collections.Counter(); bad = []; good = []
    for (f, d), v, t in zip(seeds, fv, tv):
        ok = v == 'valid'; k = 'unknown' if v.startswith('unknown') else 'valid' if ok else 'rejected'
        tally['seed: %s, wasm-tools %s' % (k, t.split()[0])] += 1
        if k != 'unknown' and k != t.split()[0]:
            bad.append({'file': os.path.relpath(f, TOP), 'lean': v, 'wasm-tools': t})
        if ok and t == 'valid':
            good.append((f, d, code_spans(d)))
    rng = random.Random(a.seed); kinds = collections.Counter(); why = collections.Counter(); unk = collections.Counter()
    with tempfile.TemporaryDirectory() as tmp:
        done = 0
        while done < a.mutants:
            n = min(4000, a.mutants - done); ms = []
            for i in range(n):
                f, d, sp = rng.choice(good); m, how = mutate(rng, d, sp)
                p = os.path.join(tmp, 'm%d.wasm' % i); open(p, 'wb').write(m); ms.append((p, f, how, m != d))
            lv, tv = lean_verdicts([m[0] for m in ms], a.j), tool_verdicts([m[0] for m in ms], a.j)
            for (p, f, how, ch), v, t in zip(ms, lv, tv):
                if not ch:
                    tally['mutant: unchanged'] += 1; continue
                k = v.split()[0]; k2 = 'rejected' if k in ('invalid', 'decode-failed') else k
                if k == 'unknown':
                    unk[v[8:]] += 1
                tally['mutant: %s, wasm-tools %s' % (k, t.split()[0])] += 1; kinds[how] += 1
                if k == 'invalid':
                    why[v[8:].split(':')[0][:50]] += 1
                if k2 != 'unknown' and k2 != t.split()[0]:
                    q = 'd%05d.wasm' % len(bad); open(os.path.join(out, 'disagree', q), 'wb').write(open(p, 'rb').read())
                    bad.append({'file': q, 'from': os.path.relpath(f, TOP), 'how': how, 'lean': v, 'wasm-tools': t})
            done += n
    json.dump({'run': a.name, 'seed': a.seed, 'features': FEATURES, 'seeds': len(seeds), 'tally': dict(tally), 'kinds': dict(kinds),
               'unknown': dict(unk), 'reasons': dict(why.most_common(40)), 'disagreements': bad[:200], 'n_disagreements': len(bad)},
              open(os.path.join(out, 'validate.json'), 'w'), indent=1)
    for k in sorted(tally): print('%7d  %s' % (tally[k], k))
    if unk: print('unknown:', dict(unk.most_common(8)))
    print('%d disagreements' % len(bad))
    for b in bad[:25]: print('  ', b)
    return 1 if bad else 0


if __name__ == '__main__':
    sys.exit(main())
