#!/usr/bin/env python3
"""Builds runs.wasm, open.wasm and the contracts here from the output of gen.py.

python3 gen.py --out DIR      the C files and examples.json (made-up data with fixed seeds)
python3 make.py DIR           needs clang and wasm-ld 18

gen.py and its functions tier_small, tier_staged, valve_frame, ctl_small and ctl_mask come from an author who worked from the words "a contract gives a
number by a long list of sorted runs, the program reads it from tables" alone.  `core_drill` and `west_class` are added here: they use the ice core of tier_staged and the line of tier_small.
`seat_zone` is a control of ARM2Lean (tests/fixtures/runs): its contract has the comparison turned round, and its table is made here from the contract."""
import json, os, re, subprocess, sys
HERE = os.path.dirname(os.path.abspath(__file__))

DRILL = '''
/* the speed of the drill at a depth of the core, in turns per minute: 45 less for each grade of dust; the answer is the share of full speed in percent */
uint32_t core_drill(int32_t depth, uint8_t *speed)
{
    uint32_t grade = (uint32_t)tier_staged(depth), turns = 900u - 45u * grade;
    speed[0] = (uint8_t)(turns >> 8);
    speed[1] = (uint8_t)turns;
    return 100u - 5u * grade;
}

/* the speed class on the western part of the line of tier_small */
uint32_t west_class(uint32_t metre) { return metre < 30000u ? (uint32_t)((track_log[metre] >> 5) & 7u) : 9u; }
'''

RUNS = '''set_option maxRecDepth 20000 in
/-- %s; each lasts until the next one begins -/
def runs : List (Nat × Nat) := [
%s]
'''
SIGNED = '''/-- the argument as the signed number that it is -/
def signed (x : BitVec 64) : Int := (x.setWidth 32).toInt
'''


def listing(runs):
    items = ['(%d, %d)' % tuple(r) for r in runs]
    return ',\n'.join('  ' + ', '.join(items[i:i + 10]) for i in range(0, len(items), 10))


def contract(name, body, sample, regions='[]'):
    return f'''import CC2Lean
open CC2Lean
namespace {name}
{body}def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[{sample}], {regions}⟩, by decide⟩
end {name}
'''


def scalar(result):
    return f'''def pre (i : In) : Bool := match i.scalars, i.regions with
  | [x], [] => x.toNat < 2^32
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, o.regions with
  | [x], [] => {result}
  | _, _ => false
'''


def region(n, result):
    return f'''def pre (i : In) : Bool := match i.scalars, i.regions with
  | [x], [out] => x.toNat < 2^32 && out.length == {n}
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, o.regions with
  | [x], [out] => {result}
  | _, _ => false
'''


def contracts(e):
    small, staged, valve = e['tier_small'], e['tier_staged'], e['valve_frame']
    grade = SIGNED + RUNS % ('where the grade of dust changes, by depth in millimetres, and the grade from there on', listing(staged['runs'])) + f'''/-- the grade of the ice at a depth; ice above the first run and depths off the core are grade {staged['default']} -/
def grade (depth : Int) : Nat :=
  if 0 ≤ depth ∧ depth ≤ {staged['hi']} then runs.foldl (fun g r => if depth.toNat < r.1 then g else r.2) {staged['default']} else {staged['outside']}
'''
    yield 'tier_small', 'i32', None, 'i32', contract('tier_small', SIGNED + RUNS % (
        'where the speed class changes along the line, by metre, and the class from there on', listing(small['runs'])) +
        f'''/-- the speed class at a metre of the line; {small['outside']} where nothing is posted and off the line -/
def speed (metre : Int) : Nat :=
  if 0 ≤ metre ∧ metre ≤ {small['hi']} then ((runs.reverse.find? (fun r => decide (r.1 ≤ metre.toNat))).map Prod.snd).getD {small['default']} else {small['outside']}
''' + scalar('o.ret.toNat == speed (signed x)'), 700), 'the speed class at the metre'
    yield 'tier_staged', 'i32', None, 'i32', contract('tier_staged', grade + scalar('o.ret.toNat == grade (signed x)'), 700), 'the grade at the depth'
    yield 'core_drill', 'i32', 2, 'u32', contract('core_drill', grade + region(
        2, 'let g := grade (signed x)\n    o.ret.toNat == 100 - 5 * g && out == [BitVec.ofNat 8 ((900 - 45 * g) / 256), BitVec.ofNat 8 (900 - 45 * g)]'), 700, '[[0, 0]]'), \
        'the share of full speed in percent; the speed, high byte first, is written'
    yield 'valve_frame', 'u32', 4, 'u32', contract('valve_frame', RUNS % (
        'the valve numbers at which the soil class changes, and the class from there on', listing(valve['runs'])) +
        f'''/-- the soil class of a valve: {valve['default']} before the first run, {valve['outside']} for a number that is no valve -/
def soil (valve : Nat) : Nat := if valve ≤ {valve['hi']} then ((runs.reverse.find? (fun r => decide (r.1 ≤ valve))).map Prod.snd).getD {valve['default']} else {valve['outside']}
/-- how long the valve is pulsed -/
def pulse (valve : Nat) : Nat := 120 + 35 * soil valve
def first (valve : Nat) : Nat := 8 * soil valve + valve % 8
''' + region(4, 'o.ret.toNat == pulse x.toNat && out == [first x.toNat, pulse x.toNat, pulse x.toNat / 256,\n'
             '      first x.toNat + pulse x.toNat % 256 + pulse x.toNat / 256].map (BitVec.ofNat 8)'), 2000, '[[0, 0, 0, 0]]'), 'the length of the pulse; the command is written'
    yield 'west_class', 'u32', None, 'u32', contract('west_class', RUNS % (
        'where the speed class changes along the whole line, by metre, and the class from there on', listing(small['runs'])) + scalar(
        'o.ret.toNat == if x.toNat < 30000 then runs.foldl (fun c r => if x.toNat < r.1 then c else r.2) %d else 9' % small['default']), 700), 'the speed class at the metre'
    yield 'ctl_small', 'i32', None, 'i32', contract('ctl_small', scalar(
        'o.ret.toNat == x.toNat * (x.toNat + 5)').replace('x.toNat < 2^32', 'x.toNat < 48'), 3), 'the pull of the spring at the notch'
    yield 'ctl_mask', 'u32', None, 'u32', contract('ctl_mask', scalar('o.ret.toNat == (11 * x.toNat + 4) % 32').replace('x.toNat < 2^32', 'x.toNat < 65536'), 3), 'the hook for the pick'


def seats():
    text = open(os.path.join(HERE, 'seat_zone', 'Contract.lean')).read()
    rows = [(int(a), int(b)) for a, b in re.findall(r'\((\d+), (\d+)\)', text.split(':= [')[1].split(']')[0])]
    table = [[z for a, z in rows if a <= seat // 2][-1] for seat in range(40960)]
    return 'static const uint8_t zones[40960] = {%s};\nuint32_t seat_zone(uint32_t seat) { return seat < 40960 ? zones[seat] : 0; }\n' % ','.join(map(str, table))


def link(tmp, out, sources, exports):
    text = ''.join(sources)
    c, o = os.path.join(tmp, out + '.c'), os.path.join(tmp, out + '.o')
    open(c, 'w').write(text)
    subprocess.run(['clang', '-Os', '-fno-builtin', '--target=wasm32', '-ffreestanding', '-c', c, '-o', o], check=True)
    subprocess.run(['wasm-ld', '--no-entry', '--gc-sections', '--strip-debug', '--export=__heap_base'] +
                   ['--export=' + x for x in exports] + [o, '-o', os.path.join(HERE, out)], check=True)


def exported(text, names):
    for n in names:
        text = re.sub(r'\b%s\(' % n, 'cc2lean_%s(' % n, text)
    return text


def main(tmp):
    e = json.load(open(os.path.join(tmp, 'examples.json')))
    names = ['tier_small', 'tier_staged', 'valve_frame', 'ctl_small', 'ctl_mask']
    src = {n: open(os.path.join(tmp, n + '.c')).read() for n in names}
    fs = names + ['core_drill', 'west_class', 'seat_zone']
    link(tmp, 'runs.wasm', [exported(src[n], fs) for n in names] + [exported(DRILL + seats(), fs)], ['cc2lean_' + n for n in fs])
    # the same table, and a function that anyone may call to change it
    w = e['tier_small']['writable_variant']
    assert src['tier_small'].count(w['replace'][0]) == 1
    link(tmp, 'open.wasm', [exported(src['tier_small'].replace(*w['replace']), fs) + w['append']], ['cc2lean_tier_small', 'tier_small_patch'])
    for n, kind, size, ret, text, result in contracts(e):
        os.makedirs(os.path.join(HERE, n), exist_ok=True)
        open(os.path.join(HERE, n, 'Contract.lean'), 'w').write(text)
        params = [{'name': 'x', 'kind': kind}] + ([{'name': 'out', 'kind': 'region', 'mode': 'inout'}] if size else [])
        open(os.path.join(HERE, n, 'contract.json'), 'w').write(json.dumps({'id': n, 'params': params, 'returns': ret, 'result': result}) + '\n')


if __name__ == '__main__':
    main(sys.argv[1])
