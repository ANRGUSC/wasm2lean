// Observe the exact, unmodified normalized guest on V8. The in-process
// debugger only reads memory. These concrete witnesses are not proofs.
// Usage: node bench/adopt-cat/check-default-layout.mjs coreutils.wasm [--applet-calls [--startup-dir NEW_DIR]]
import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { mkdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { Session } from 'node:inspector';
import { promisify } from 'node:util';

const heapWords = Object.entries(JSON.parse(readFileSync(new URL('./heap-layout.json', import.meta.url))));
assert.equal(heapWords.length, 351, 'incomplete destructor footprint');
const inspectApplet = process.argv.includes('--applet-calls');
const startupDir = process.argv.includes('--startup-dir') ?
  process.argv[process.argv.indexOf('--startup-dir') + 1] : null;
if (startupDir !== null) {
  assert.ok(inspectApplet && startupDir, 'use --applet-calls --startup-dir NEW_DIR');
  mkdirSync(startupDir);
}
// Save both sides of each *still assumed* call for separate execution by
// CheckStartup.lean. Require all other input lengths to give the same frames.
const pending = new Set([43, 147, 455, 660, 18, 26, 28]);
const bytes = readFileSync(process.argv[2]);
const digest = createHash('sha256').update(bytes).digest('hex');
assert.equal(digest, '316191156f08cebc9c0f3e1046a5e1163a316a17fc9810c0db82f19ee7f95fa0',
  'byte offsets apply only to the canonical normalized cat');

// Offsets in the exact binary. Inspect f100 after the argument thunk,
// then f99 after publication, after the name copy and at lookup.
const THUNK_RETURN = 0x14201, ARGV = 0x13234, COPIED = 0x132b1, LOOKUP = 0x13c32;
const ITERATE = 0x1428d, COMPONENT = 0x14297;
const READ = 52301, DROP = 61283, SHUTDOWN = 94226, RELEASE = 94776, RETURN = 94783;
const DISPATCH = 81693, PREHEADER = 8267, TAIL = 82241, FREE_NAME = 82247;
const VECTOR = 81706, APPLET = 2363, MAIN_RESULT = 82256;
const offsets = [THUNK_RETURN, ARGV, COPIED, ITERATE, COMPONENT, LOOKUP, DISPATCH, VECTOR, APPLET,
  PREHEADER, READ, DROP, TAIL, FREE_NAME, MAIN_RESULT, SHUTDOWN, RELEASE, RETURN];

// Every call from f17 on the no-options path, through stdin initialization.
// The normalized guest uses a five-byte padded function index. The indirect
// type-id call returns across a branch, so its next stop is the join point.
// Each row names the opcode offset, direct target (or slot), arguments and
// expected results. Never use these values to supply a guest response.
const calls = [
  [0x954, 18, [982688], []],
  [0xa08, 813, [12], [1669904]],
  [0xaf5, 816, [1658992], []],
  [0x1346, 20, [1048232, 982528], []],
  [0x136c, 21, [982528, 1624688, 3], []],
  [0x13b0, 22, [3, 1], [1658992]],
  [0x140e, 26, [982432, 982688, 982496, 1], []],
  [0x1441, 816, [1624688], []],
  [0x1466, 816, [1669904], []],
  [0x1473, 28, [982688], []],
  [0x151e, 29, [982396, 1111769, 15], [0]],
  [0x1537, 29, [982396, 1111806, 6], [0]],
  [0x1550, 29, [982396, 1111812, 8], [0]],
  [0x1569, 29, [982396, 1111800, 1], [0]],
  [0x1582, 29, [982396, 1111801, 1], [0]],
  [0x1597, 29, [982396, 1111784, 16], [0]],
  [0x15b7, 29, [982396, 1111829, 9], [0]],
  [0x15d0, 29, [982396, 1111812, 8], [0]],
  [0x15e5, 29, [982396, 1111800, 1], [0]],
  [0x15fd, 29, [982396, 1111812, 8], [0]],
  [0x1612, 29, [982396, 1111838, 9], [0]],
  [0x1627, 29, [982396, 1111801, 1], [0]],
  [0x163d, 29, [982396, 1111756, 13], [0]],
  [0x1a18, null, [982688, 1670920, 108], []],
  [0x2023, 45, [], []],
  [0x202c, 784, [0], [0]],
];
// Direct calls within f99's utility lookup and f105's locale setup.
// Check the children of f105 separately, so no observation spans another.
const startupCalls = [
  [0x132ba, 101, [1048400, 1624672, 3], []],
  [0x1367c, 813, [3], [1624688]],
  [0x136b5, 21, [1048512, 1624688, 3], []],
  [0x1463a, 43, [1048192, 1049237, 1048048], []],
  [0x1478a, 147, [1047928, 1613996, 4], []],
  [0x1481e, 813, [5], [1624704]],
  [0x148c9, 86, [1048048, 1048192], []],
  [0x14984, 813, [5], [1624928]],
  [0x149e3, 816, [1624704], []],
  [0x149f4, 455, [1048192, 1624928, 5], []],
  [0x14a85, 816, [1624928], []],
  [0x14b45, 455, [1048192, 1112780, 5], []],
  [0x14bc1, 660, [1048192, 1047928, 1624688, 3], []],
  [0x14d3c, 661, [1047856, 1047928], [1]],
  [0x152b6, 813, [3], [1624704]],
  [0x1535b, 637, [1047808], []],
];
// Read the exact literals in the checked-in Lean obligations. This diagnostic
// never writes guest memory. It recomputes the in-function memory effects
// between two helper calls and observes each helper's actual return memory.
function localePlan() {
  const src = readFileSync(new URL('./CatLocale.lean', import.meta.url), 'utf8');
  const steps = [null], loads = new Map();
  for (const [, i, rhs] of src.matchAll(/^  let m([1-9]\d*)(?: : Room)? := (.+)$/gm)) {
    assert.equal(+i, steps.length);
    if (rhs === 'h.after' + i || (+i === 64 && rhs === 'm63') ||
        (/^⟨CatLocale/.test(rhs) && [12, 25, 26, 31, 37, 95].includes(+i))) { steps.push(null); continue; }
    const op = /^m(\d+)\.(put8|put16|put32|put64|move) (\d+) (\d+)(?:#(\d+)| (\d+) \(by decide\) \(by decide\))$/.exec(rhs);
    assert.ok(op, rhs);
    const [, prev, action, addr, value, width, length] = op;
    assert.equal(+prev + 1, +i);
    if (action === 'move') {
      steps.push(b => b.copyWithin(+addr, +value, +value + +length));
    } else {
      assert.equal(action, 'put' + width);
      steps.push(b => width === '64' ? b.writeBigUInt64LE(BigInt(value), +addr)
                                      : b.writeUIntLE(+value, +addr, +width / 8));
    }
  }
  assert.equal(steps.length, 102);
  for (const [, width, i, addr, value, suffix] of src.matchAll(
    /^  load\w+ : Mem\.load(\d+) \(frames\.snap (\d+)\) (\d+) = some (\d+)#(\d+)$/gm)) {
    assert.equal(width, suffix);
    if (!loads.has(+i)) loads.set(+i, []);
    loads.get(+i).push(b => {
      const word = width === '64' ? b.readBigUInt64LE(+addr) : BigInt(b.readUIntLE(+addr, +width / 8));
      assert.equal(word, BigInt(value), 'locale load at step ' + i + ', address ' + addr);
    });
  }
  const count = [...loads.values()].flat().length;
  assert.equal(count, 107);
  assert.equal(count, [...src.matchAll(/^  load\w+ : Mem\.load/gm)].length);
  let extra = 0;
  for (const [, i, file, layout, snap] of src.matchAll(
    /^  layout(\d+) : (CatLocale\w+)\.(\w+) \(frames\.snap (\d+)\)$/gm)) {
    assert.equal(i, snap);
    const source = readFileSync(new URL('./' + file + '.lean', import.meta.url), 'utf8');
    const fields = source.split('structure ' + layout + ' ')[1].split('\n\n')[0];
    if (!loads.has(+i)) loads.set(+i, []);
    for (const [, addr, value] of fields.matchAll(/m\.load32 (\d+) = some (\d+)#32/g)) {
      loads.get(+i).push(b => assert.equal(b.readUInt32LE(+addr), +value, file + ' at ' + addr));
      extra++;
    }
  }
  assert.equal(extra, 21);
  return { steps, loads, count: count + extra };
}
// Collect the direct applet reads and the three nested sets of layout facts.
// Every collected read must be matched by a state observed in the guest.
function appletPlan() {
  const source = readFileSync(new URL('./CatAppletPrefix.lean', import.meta.url), 'utf8');
  const free = readFileSync(new URL('./CatAppletFree.lean', import.meta.url), 'utf8');
  const names = readFileSync(new URL('./CatAppletName.lean', import.meta.url), 'utf8');
  const direct = source.split('structure Inputs ')[1].split('\n\n')[0]
    .replace(/: (allocated|parsed)\.load(\d+) /g, ': Mem.load$2 $1 ');
  const nested = [];
  for (const [type, state, count] of [['Copied', 'command', 3], ['Parsed', 'parsed', 6]]) {
    assert.ok(direct.includes('CatAppletFree.' + type + ' ' + state));
    const fields = free.split('structure ' + type + ' ')[1].split('\n\n')[0];
    const reads = fields.match(/m\.load32 \d+ = some \d+#32/g);
    assert.equal(reads.length, count);
    for (const read of reads) nested.push('  heap : ' + read.replace('m.load32', 'Mem.load32 ' + state));
  }
  assert.ok(direct.includes('CatAppletName.bytes command'));
  const name = names.split('def bytes ')[1].split('\n\n')[0].match(/m\.load8 \d+ = some \d+#8/g);
  assert.equal(name.length, 3);
  for (const read of name) nested.push('  byte : ' + read.replace('m.load8', 'Mem.load8 command'));
  const input = [direct, ...nested].join('\n');
  const loads = new Map();
  for (const [, width, expr, addr, value, suffix] of input.matchAll(
    /^  \w+ : Mem\.load(\d+) (.+) (\d+) = some (\d+)#(\d+)$/gm)) {
    assert.equal(width, suffix);
    const state = expr.replace('(after13 (argMatches parsedMatches))', 'flag13');
    if (!loads.has(state)) loads.set(state, []);
    loads.get(state).push(b => {
      const word = width === '64' ? b.readBigUInt64LE(+addr) : BigInt(b.readUIntLE(+addr, +width / 8));
      assert.equal(word, BigInt(value), 'applet load at ' + state + ', address ' + addr);
    });
  }
  const count = [...loads.values()].flat().length;
  assert.equal(count, 66);
  assert.equal(count, [...input.matchAll(/^  \w+ : Mem\.load/gm)].length);
  const steps = new Map();
  for (const [, name, body] of source.matchAll(/^def (\w+) \(m : Mem\) : Mem :=\n((?:  .+\n)+)/gm)) {
    const actions = [];
    for (const [, width, addr, value, suffix] of body.matchAll(/\.write(\d+) (\d+) (\d+)#(\d+)/g)) {
      assert.equal(width, suffix);
      actions.push(b => width === '64' ? b.writeBigUInt64LE(BigInt(value), +addr)
                                      : b.writeUIntLE(+value, +addr, +width / 8));
    }
    assert.equal(actions.length, body.match(/\.write/g)?.length, name);
    steps.set(name, actions);
  }
  const regions = new Map([
    [0x954, ['command']],
    [0xa08, ['allocated', 'vector', 'copiedArg']],
    [0xaf5, ['released', 'args', 'path']],
    [0x1346, ['component']],
    [0x136c, ['validated']],
    [0x13b0, ['nameBuf', 'commandName']],
    [0x140e, ['parsed']],
    [0x1441, ['releasedName']],
    [0x1466, ['releasedArgs']],
    [0x1473, ['parsedMatches', 'matchA', 'matchB', 'argMatches']],
    [0x163d, ['flag13', 'options', 'lineHead', 'lineTail', 'iterator']],
    [0x1a18, ['(typed (iterator flag13))']],
  ]);
  // Replay allocator traces, including reads of newly written headers.
  const traces = new Map();
  const localeFree = readFileSync(new URL('./CatLocaleFree.lean', import.meta.url), 'utf8');
  const drop = readFileSync(new URL('./CatLocaleDrop.lean', import.meta.url), 'utf8');
  for (const address of [1658992, 1624688, 1669904, 1624704, 1624928, 1624800]) {
    const definition = address === 1624800 ? drop.split('def release : Trace :=')[1]
      : (free + localeFree).split('def t816_' + address + ' : Trace :=')[1];
    const body = definition.split('\n\n')[0];
    const ops = [...body.matchAll(/\.(read|write) (\d+) (\d+)/g)];
    assert.ok(ops.length > 0);
    assert.equal(body.replace(/\.(read|write) \d+ \d+|\.seq|[()\s]/g, ''), '');
    traces.set(address, m => {
      for (const [, op, a, v] of ops) {
        if (op === 'read') assert.equal(m.readUInt32LE(+a), +v, 'allocator read ' + a);
        else m.writeUInt32LE(+v, +a);
      }
    });
  }
  return { loads, steps, regions, count, traces };
}
// Expected word stores on the exact successful caller path, keyed by call offset.
const writesByCall = new Map([
  [0x1481e, [[1624700, 19], [1624716, 19], [1624168, 0], [1624180, 0]]],
  [0x148c9, [[1048204, 5], [1048048, 0]]],
  [0x14984, [[1624940, 13409], [1624184, 1624936], [1624172, 13408], [1624924, 19]]],
  [0x152b6, [[1624160, 16], [1624700, 19], [1624716, 19]]],
  [0xa08, [[1669916, 1025], [1670936, 1024], [1669900, 19], [1624168, 1024], [1624180, 1669912]]],
  [0x13b0, [[1624160, 16], [1658988, 19], [1659004, 51]]],
  [0x2023, [[1689132, 14753], [1624184, 1689128], [1624172, 14752], [1680924, 8211],
    [1623784, 0], [1623788, 0], [1623780, 8192], [1623776, 1680928]]],
]);
const applet = inspectApplet ? appletPlan() : undefined;
function flagPlan() {
  const src = readFileSync(new URL('./CatAppletFlags.lean', import.meta.url), 'utf8');
  const checks = [];
  for (const [, key, width, address, expected, suffix] of src.matchAll(
    /^  at(\d+) : base\.load(\d+) (\d+) = some (\d+)#(\d+)$/gm)) {
    assert.equal(width, suffix);
    assert.equal(key, address);
    checks.push(b => {
      const word = width === '64' ? b.readBigUInt64LE(+address) : BigInt(b.readUIntLE(+address, +width / 8));
      assert.equal(word, BigInt(expected), 'flag table load at ' + address);
    });
  }
  assert.equal(checks.length, 131);
  return checks;
}
const flagChecks = inspectApplet ? flagPlan() : undefined;
const locale = inspectApplet ? localePlan() : undefined;
const localeOffsets = new Set(startupCalls.slice(3).map(([at]) => at));
const callStops = new Map();
if (inspectApplet) {
  for (const [at, target, args, results] of [...startupCalls, ...calls]) {
    let resume = target === null ? 0x1a5f : at + 6;
    // V8 resumes at the first executable instruction after empty block headers.
    while (bytes[resume] === 0x02 && bytes[resume + 1] === 0x40) resume += 2;
    assert.equal(bytes[at], target === null ? 0x11 : 0x10);
    if (target !== null) {
      assert.deepEqual([...bytes.subarray(at + 1, at + 6)],
        [(target & 127) | 128, (target >> 7) | 128, 128, 128, 0]);
    }
    callStops.set(at, { at, target, args, results });
    callStops.set(resume, { at });
  }
  offsets.push(...callStops.keys());
}

// Reading the V8 Wasm locals while paused distinguishes an absent
// iterator (null) from an exhausted one (cursor equals end).
function properties(object) {
  let result, error;
  session.post('Runtime.getProperties', { objectId: object.objectId }, (err, response) => {
    error = err;
    result = response?.result;
  });
  if (error) throw error;
  assert.ok(result, 'V8 local inspection must finish before resuming the guest');
  return result;
}

function operandStack(frame) {
  const scope = frame.scopeChain.find(s => s.type === 'wasm-expression-stack');
  const stack = properties(scope.object).find(x => x.name === 'stack');
  return properties(stack.value).map(x => {
    const entry = properties(x.value).find(y => y.name === 'value');
    assert.ok(Number.isInteger(entry.value.value));
    return entry.value.value >>> 0;
  });
}

function locals(frame) {
  const scope = frame.scopeChain.find(s => s.type === 'local');
  const vars = properties(scope.object);
  return i => {
    const entry = vars.find(x => x.name === '$var' + i);
    assert.ok(entry, 'missing local ' + i);
    const value = properties(entry.value).find(x => x.name === 'value').value.value;
    assert.ok(Number.isInteger(value));
    return value >>> 0;
  };
}

function writer(v) {
  assert.equal(v.getUint8(1623768), 0);
  assert.equal(v.getUint8(1623728), 3);
  assert.equal(v.getBigUint64(1623752, true), 1n);
  assert.equal(v.getBigUint64(1623688, true), 0n);
  assert.equal(v.getUint8(1623700), 0);
  assert.equal(v.getUint32(1623704, true), 0);
  assert.equal(v.getUint8(1623720), 0);
  assert.equal(v.getUint32(1623716, true), 0);
  const capacity = v.getUint32(1623708, true), ptr = v.getUint32(1623712, true);
  assert.ok(capacity > 0 && ptr > 0 && ptr + capacity <= v.byteLength);
  return { capacity, ptr };
}

function heap(v) {
  const word = a => v.getUint32(a, true);
  const region = (p, size) => {
    assert.ok(p >= 1623792 && p + size <= v.byteLength, 'heap range');
    return p;
  };
  const vector = (p, stride) => {
    assert.equal(word(p), 4);
    assert.equal(word(p + 8), 1);
    return region(word(p + 4), 4 * stride);
  };
  assert.equal(word(982396), 16);
  region(word(982400), 16 * 8);
  assert.equal(word(982408), 16);
  const base = region(word(982412), 16 * 60);
  assert.equal(word(982416), 11);
  assert.equal(word(982420), 0);
  for (let i = 0; i < 11; ++i) {
    const entry = base + 60 * i;
    vector(entry + 20, 4);
    const objects = vector(vector(entry + 32, 12), 24);
    const object = region(word(objects), 4);
    assert.equal(word(object), 1, 'reference count');
    const strings = vector(vector(entry + 44, 12), 12);
    assert.ok(word(strings) > 0);
    region(word(strings + 4), word(strings));
  }
  return { entries: 11, base };
}

// Reconstruct the memory expressions used in the guest proofs. Each
// transformation operates on a snapshot and leaves guest memory untouched.
function publishArguments(m) {
  assert.equal(m.readUInt32LE(1048380), 1, 'argument count');
  m.writeUInt32LE(m.readUInt32LE(1048380), 1623432);
  m.writeBigUInt64LE(m.readBigUInt64LE(1048372), 1623424);
  m[1623436] = 3;
}

// The stores of splitReusedArgv followed by the three-byte memory.copy.
function copyName(m) {
  assert.equal(m[1623436], 3);
  const words = [
    [1623432, 1], [1623428, 1624736], [1624744, 3], [1624740, 1624720],
    [1624184, 1624792], [1624160, 64], [1624168, 0], [1624256, 1624664],
    [1624672, 1624248],
  ];
  for (const [addr, value] of words) {
    assert.equal(m.readUInt32LE(addr), value, 'argv or heap word at ' + addr);
  }
  for (const [addr, value] of [
    [1624160, 0], [1624668, 19], [1624712, 32], [1624684, 33],
    [1624180, 1624680], [1624168, 32],
  ]) m.writeUInt32LE(value, addr);
  m.copyWithin(1624672, 1624720, 1624723);
  assert.equal(m.subarray(1624672, 1624675).toString(), 'cat');
}

// The input to the path iterator in CatUtilityName.frame.
function pathFrame(m) {
  m[1048382] = 0;
  m.writeUInt32LE(3, 1048356);
  m.writeUInt32LE(1624672, 1048352);
  m.writeUInt16LE(513, 1048380);
  m[1048360] = 255;
}

// f597 finds no slash in "cat". f20 transfers all 28 bytes of the
// component, including the unchanged padding and unused variant fields.
function pathComponent(m) {
  m.writeUInt32LE(3, 1048300);
  m.writeUInt32LE(1624672, 1048296);
  m[1048292] = 9;
  m.writeUInt32LE(3, 1048288);
  m.copyWithin(1048324, 1048292, 1048320);
  m.writeUInt32LE(0, 1048356);
}

// Reconstruct the remaining writes through the selector.
function selectUtility(m) {
  assert.deepEqual([m[1048324], m.readUInt32LE(1048328), m.readUInt32LE(1048332)],
    [9, 1624672, 3], 'normal path component');
  assert.equal(m.subarray(1624672, 1624675).toString(), 'cat');
  const write = (pairs) => {
    for (const [addr, value] of pairs) m.writeUInt32LE(value, addr);
  };
  write([[1048360, 3], [1048356, 1624672], [1048352, 0], [1048404, 3], [1048400, 1624672]]);
  assert.ok(m.length >= 1624716);
  for (const [addr, value] of [
    [1624184, 1624792], [1624160, 0], [1624168, 32], [1624180, 1624680],
  ]) assert.equal(m.readUInt32LE(addr), value, 'name allocator word ' + addr);
  write([[1624700, 17], [1624712, 16], [1624684, 19], [1624168, 16], [1624180, 1624696]]);
  assert.equal(m.subarray(1111441, 1111444).toString(), 'cat');
  m[1624690] = m[1111443];
  m.writeUInt16LE(m.readUInt16LE(1111441), 1624688);
  write([[1048520, 3], [1048516, 1624688], [1048512, 0], [1048512, 1059248], [1048432, 1059256]]);
}

// The exact-fit victim path in CatDispatchAllocation.allocate.
function reserveDispatch(m) {
  assert.ok(m.length >= 1659008);
  for (const [addr, value] of [
    [1624184, 1668136], [1624160, 65552], [1624168, 16], [1624180, 1658984], [1659004, 50],
  ]) assert.equal(m.readUInt32LE(addr), value, 'dispatch allocator word ' + addr);
  for (const [addr, value] of [
    [1658988, 19], [1659004, 51], [1624168, 0], [1624180, 0],
  ]) m.writeUInt32LE(value, addr);
}

function dispatchMemory(m, local) {
  const vec = local(5);
  assert.ok(vec > 0);
  m.writeUInt32LE(local(8), vec + 8);
  m.writeUInt32LE(local(7), vec + 4);
  m.writeUInt32LE(local(8), vec);
  m.writeUInt32LE(local(10), 1048532);
  m.writeUInt32LE(local(9), 1048528);
  m.writeUInt32LE(1, 1048520);
  m.writeUInt32LE(vec, 1048516);
  m.writeUInt32LE(vec, 1048512);
  m.writeUInt32LE(vec + 12, 1048524);
}

function dropMem(m, input) {
  m.fill(0, 982688, 982688 + 65536);
  for (let pos = 0; ; pos += 65536) {
    const chunk = input.subarray(pos, pos + 65536);
    m[982367] = 0;
    m.writeBigUInt64LE(0n, 1623784);
    m.writeUInt32LE(982688, 982344);
    m.writeUInt32LE(65536, 982348);
    chunk.copy(m, 982688);
    m.writeUInt32LE(chunk.length, 982340);
    m.writeUInt32LE(255, 982528);
    m.writeUInt32LE(chunk.length, 982532);
    m[1623772] = 0;
    if (!chunk.length) break;
    m.writeUInt32LE(982688, 982360);
    m.writeUInt32LE(chunk.length, 982364);
    m.writeUInt32LE(chunk.length, 982356);
  }
}

function beforeFree(m) {
  m[1623768] = 2;
  m[1048575] = 0;
  m[1048551] = 0;
  m[1623700] = 1;
  m.writeBigUInt64LE(1n, 1623688);
  m.writeUInt32LE(1, 1623696);
  m.writeUInt32LE(0xffffffff, 1623704);
  m[1048552] = 255;
}

// Record the observed allocator footprint without assuming the same
// free-list placement or number of changed words on another guest.
function releaseChanges(before, after) {
  assert.equal(after.length, before.length);
  const changes = [];
  for (let address = 0; address < before.length; address += 4) {
    const oldValue = before.readUInt32LE(address);
    const newValue = after.readUInt32LE(address);
    if (oldValue !== newValue) changes.push([address, oldValue, newValue]);
  }
  return changes;
}

function finished(m) {
  m.writeBigUInt64LE(4294967296n, 1623708);
  m.writeUInt32LE(0, 1623704);
  m.writeUInt32LE(0, 1623696);
  m[1623720] = 0;
  m.writeUInt32LE(0, 1623716);
  m.writeBigUInt64LE(0n, 1623688);
  m[1623700] = 0;
  m[1623768] = 3;
}

// Minimal deterministic WASI Preview 1 fixture matching catInitial. Any
// import outside the observed path fails, including fd_close and proc_exit.
function run(mod, length) {
  const input = Buffer.from(Array.from({ length }, (_, i) => i % 256));
  const output = [], stops = [], trace = [];
  let cursor = 0, memory, failure, initialWriter, args, afterFree, iterator;
  let expected, suspended, localeMemory;
  let appletMemory, appletReads = 0, appletSegments = 0;
  function returned(at) {
    if (!applet.regions.has(at)) return;
    appletMemory = snapshot();
    const [base, ...changes] = applet.regions.get(at);
    const read = name => {
      for (const verify of applet.loads.get(name) ?? []) {
        verify(appletMemory);
        appletReads++;
      }
    };
    read(base);
    for (const name of changes) {
      if (name === 'commandName') appletMemory.copyWithin(1658992, 1624688, 1624691);
      for (const write of applet.steps.get(name)) write(appletMemory);
      read('(' + name + ' ' + base + ')');
    }
  }
  let helperMemory, helperCalls = 0;
  let flagMemory, flagCalls = 0;
  let step = 0, segments = 0;
  function untilHelper() {
    while (true) {
      for (const verify of locale.loads.get(step) ?? []) verify(localeMemory);
      if (++step === locale.steps.length || !locale.steps[step]) break;
      locale.steps[step](localeMemory);
    }
    assert.ok(localeMemory.equals(new Uint8Array(memory.buffer)), 'locale memory before helper ' + segments);
    segments++;
  }
  const observed = [], fdStats = [];
  function frame(name) {
    if (!startupDir) return;
    const path = join(startupDir, name);
    const live = Buffer.from(memory.buffer);
    if (length === 0) writeFileSync(path, live, { flag: 'wx' });
    else assert.ok(readFileSync(path).equals(live), 'input-dependent frame ' + path);
  }
  const snapshot = () => Buffer.from(new Uint8Array(memory.buffer));
  const check = name => {
    const actual = Buffer.from(memory.buffer);
    assert.equal(actual.length, expected.length, name + ': memory size changed');
    if (!actual.equals(expected)) {
      const index = actual.findIndex((x, i) => x !== expected[i]);
      assert.fail(name + ': first differing byte at ' + index +
        ', expected ' + expected[index] + ', got ' + actual[index]);
    }
  };
  const view = () => new DataView(memory.buffer);
  const put = (a, x) => view().setUint32(a, x, true);
  const imports = Object.fromEntries(WebAssembly.Module.imports(mod).map(({ name }) =>
    [name, () => { throw Error('unexpected import ' + name); }]));
  Object.assign(imports, {
    args_sizes_get(n, size) { put(n, 1); put(size, 4); return 0; },
    args_get(ptr, buf) {
      put(ptr, buf);
      new Uint8Array(memory.buffer, buf, 4).set([99, 97, 116, 0]);
      return 0;
    },
    environ_sizes_get(n, size) {
      assert.deepEqual([n, size, view().byteLength], [1047404, 1047400, 25 * 65536]);
      put(n, 0); put(size, 0); return 0;
    },
    fd_fdstat_get(fd, p) {
      assert.equal(view().byteLength, 26 * 65536);
      fdStats.push([fd, p]);
      view().setBigUint64(p, 0n, true);
      view().setBigUint64(p + 8, 0x3fffffffn, true);
      view().setBigUint64(p + 16, 0x3fffffffn, true);
      return 0;
    },
    fd_read(fd, iv, n, count) {
      assert.deepEqual([fd, iv, n, count], [0, 982344, 1, 982340]);
      assert.equal(view().getUint32(iv, true), 982688);
      assert.equal(view().getUint32(iv + 4, true), 65536);
      const chunk = input.subarray(cursor, cursor + 65536);
      new Uint8Array(memory.buffer, 982688, chunk.length).set(chunk);
      put(count, chunk.length);
      cursor += chunk.length;
      return 0;
    },
    fd_write(fd, iv, n, count) {
      assert.deepEqual([fd, iv, n, count], [1, 982360, 1, 982356]);
      assert.equal(view().getUint32(iv, true), 982688);
      const size = view().getUint32(iv + 4, true);
      output.push(Buffer.from(new Uint8Array(memory.buffer, 982688, size)));
      put(count, size);
      return 0;
    },
  });
  WebAssembly.Module.imports(mod).forEach(({ name }, index) => {
    const call = imports[name];
    imports[name] = (...args) => {
      trace.push(index);
      return call(...args);
    };
  });
  const instance = new WebAssembly.Instance(mod, { wasi_snapshot_preview1: imports });
  memory = instance.exports.memory;
  function paused({ params }) {
    try {
      const offset = params.callFrames[0].location.columnNumber;
      if (callStops.has(offset)) {
        const { at, target, args, results } = callStops.get(offset);
        const stack = operandStack(params.callFrames[0]);
        if (offset === at) {
          assert.equal(suspended, undefined);
          assert.ok(stack.length >= args.length);
          const cut = stack.length - args.length;
          assert.deepEqual(stack.slice(cut), args, 'call operands at ' + at);
          if (pending.has(target)) frame(at.toString(16) + '.before');
          if (writesByCall.has(at)) {
            helperMemory = snapshot();
            for (const [a, v] of writesByCall.get(at)) helperMemory.writeUInt32LE(v, a);
            if (target === 45) {
              helperMemory[1623796] = 3;
              helperMemory[1623772] = 0;
              helperMemory[1623792] = 0;
            }
          } else if ([0xaf5, 0x1346, 0x136c, 0x1441, 0x1466, 0x14d3c,
                      0x149e3, 0x14a85, 0x1535b].includes(at)) {
            helperMemory = snapshot();
            if (target === 816) applet.traces.get(args[0])(helperMemory);
            else if (target === 637) applet.traces.get(1624800)(helperMemory);
            else if (target === 20) {
              helperMemory.writeUInt32LE(3, 982348);
              helperMemory.writeUInt32LE(1624688, 982344);
              helperMemory.writeUInt8(9, 982340);
              helperMemory.writeUInt32LE(3, 982336);
              helperMemory.copyWithin(1048232, 982340, 982368);
              helperMemory.writeUInt32LE(0, 982532);
            } else if (target === 21) {
              helperMemory.writeUInt32LE(3, 982536);
              helperMemory.writeUInt32LE(1624688, 982532);
              helperMemory.writeUInt32LE(0, 982528);
            } else assert.equal(target, 661); // read-only language comparison
          }
          if (target === 29) {
            flagMemory = snapshot();
            if (!flagCalls) for (const check of flagChecks) check(flagMemory);
            flagMemory.writeUInt32LE(args[2], 982292);
            flagMemory.writeUInt32LE(args[1], 982288);
            flagMemory.writeBigUInt64LE(4037831115624982270n, 982312);
            flagMemory.writeBigUInt64LE(1403214430506635041n, 982304);
          }
          if (appletMemory) {
            assert.ok(appletMemory.equals(new Uint8Array(memory.buffer)), 'applet memory before ' + at);
            appletSegments++;
            appletMemory = undefined;
          }
          if (localeOffsets.has(at)) untilHelper();
          suspended = { base: stack.slice(0, cut), results, imports: trace.length,
            call: { at, ...(target === null ? { slot: args.at(-1) } : { target }),
              args: target === null ? args.slice(0, -1) : args } };
        } else {
          assert.equal(suspended.call.at, at);
          if (pending.has(suspended.call.target)) frame(at.toString(16) + '.after');
          if (localeOffsets.has(at)) localeMemory = snapshot();
          if (suspended.call.target === 29) {
            assert.ok(flagMemory.equals(new Uint8Array(memory.buffer)), 'flag memory at ' + at);
            flagCalls++;
          }
          if (helperMemory) {
            assert.ok(helperMemory.equals(new Uint8Array(memory.buffer)), 'helper memory at ' + at);
            helperCalls++;
            helperMemory = undefined;
          }
          returned(at);
          assert.deepEqual(stack, [...suspended.base, ...suspended.results], 'call result at ' + at);
          const imports = trace.slice(suspended.imports);
          const expectedImports = { 147: [4], 18: [6], 784: [6] };
          assert.deepEqual(imports, expectedImports[suspended.call.target] ?? []);
          observed.push({ ...suspended.call, results: suspended.results, imports });
          suspended = undefined;
        }
        return;
      }
      stops.push(offset);
      const v = view();
      assert.equal(v.getUint32(1623968, true), 0, 'exit status');
      if (offset === THUNK_RETURN) {
        assert.deepEqual(trace, [0, 1], 'args_sizes_get and args_get');
        expected = snapshot();
        publishArguments(expected);
        return;
      }
      if (offset === ARGV) {
        check('publishArguments');
        expected = snapshot();
        copyName(expected);
        return;
      }
      if (offset === COPIED) {
        check('copyName');
        pathFrame(expected);
        const get = locals(params.callFrames[0]);
        assert.deepEqual(Array.from({ length: 13 }, (_, i) => get(i)),
          [1048384, 1, 1624736, 3, 1624672, 1624720, 0, 0, 0, 0, 0, 0, 0]);
        return;
      }
      if (offset === ITERATE) {
        check('pathFrame');
        pathComponent(expected);
        assert.deepEqual(operandStack(params.callFrames[0]), [1048324, 1048352]);
        return;
      }
      if (offset === COMPONENT) {
        assert.deepEqual(trace, [0, 1]);
        check('pathComponent');
        selectUtility(expected);
        return;
      }
      if (offset === LOOKUP) {
        check('selectUtility');
        if (inspectApplet) localeMemory = snapshot();
        const get = locals(params.callFrames[0]);
        assert.equal(get(5), 1059256, 'selector address');
        assert.deepEqual([get(0), get(3), get(4), v.getUint32(get(5), true)],
          [1048384, 3, 1624672, 96], 'command lookup');
        return;
      }
      if (offset === VECTOR) {
        check('reserveDispatch');
        assert.equal(locals(params.callFrames[0])(5), 1658992, 'argument vector');
        expected = snapshot();
        dispatchMemory(expected, locals(params.callFrames[0]));
        return;
      }
      if (offset === APPLET) {
        frame('applet');
        return check('dispatchMemory');
      }
      if (offset === MAIN_RESULT) {
        expected = snapshot();
        beforeFree(expected);
        return;
      }
      if (offset === DISPATCH || offset === TAIL) {
        const get = locals(params.callFrames[0]);
        assert.deepEqual([get(0), get(3), get(4), get(6)], [1048384, 3, 1624672, 96]);
        if (offset === TAIL) {
          assert.equal(get(5), 0, 'applet status');
        } else {
          assert.equal(v.getUint32(1048432, true), 0xffffffff, 'locale result');
          assert.equal(get(5), 0xffffffff, 'locale sentinel in local 5');
          expected = snapshot();
          frame('locale');
          reserveDispatch(expected);
        }
        return;
      }
      if (offset === FREE_NAME) return;
      if (offset === PREHEADER) {
        frame('preheader');
        const get = locals(params.callFrames[0]);
        assert.equal(get(1), 982368);
        for (const [addr, value] of heapWords) {
          assert.equal(v.getUint32(Number(addr), true), value, 'cleanup precondition at ' + addr);
        }
        assert.deepEqual(writer(v), { capacity: 1024, ptr: 1668400 });
        assert.equal(get(2), get(8), 'no pending input');
        assert.equal(get(19), 0, 'plain stdin');
        expected = snapshot();
        dropMem(expected, input);
        iterator = { cursor: get(3), end: get(31) };
        assert.ok(iterator.cursor !== 0 && iterator.cursor === iterator.end,
          'default iterator must be non-null and exhausted');
      }
      if (offset === PREHEADER || offset === READ || offset === DROP) {
        assert.equal(v.getUint8(982477), 0, 'buffered output flag');
        assert.equal(v.getUint32(982484, true), 0, 'optional allocation');
        assert.equal(v.getUint32(982492, true), 0, 'error payload');
        assert.equal(v.getUint8(1623772), 0, 'stdin lock');
        assert.equal(v.getUint32(1623780, true), 8192);
        assert.equal(v.getUint32(1623784, true), 0);
        assert.equal(v.getUint32(1623788, true), 0);
        if (offset === DROP) {
          check('dropMem');
          args = heap(v);
        }
      }
      if (offset === PREHEADER || offset === READ || offset === DROP || offset === SHUTDOWN) {
        initialWriter ??= writer(v);
        assert.deepEqual(writer(v), initialWriter);
      } else {
        const borrow = v.getUint32(1623704, true), readers = v.getUint32(1623696, true);
        assert.deepEqual([borrow, readers], [0xffffffff, 1]);
        assert.equal(v.getUint32(1623712, true), initialWriter.ptr);
        if (offset === RELEASE) check('beforeFree');
        if (offset === RETURN) {
          afterFree = { borrow, readers,
            changedWords: releaseChanges(expected, Buffer.from(memory.buffer)) };
          expected = snapshot();
          finished(expected);
        }
      }
    } catch (e) {
      failure ??= e;
    } finally {
      session.post('Debugger.resume');
    }
  }
  session.on('Debugger.paused', paused);
  try {
    instance.exports._start();
  } finally {
    session.off('Debugger.paused', paused);
  }
  if (failure) throw failure;
  if (inspectApplet) {
    assert.equal(suspended, undefined);
    assert.deepEqual(observed.map(x => x.at), [...startupCalls, ...calls].map(x => x[0]));
  }
  if (inspectApplet) {
    assert.equal(flagCalls, 13);
    assert.equal(helperCalls, 16);
    assert.equal(appletReads, applet.count);
    assert.equal(appletSegments, applet.regions.size);
    assert.equal(step, locale.steps.length);
    assert.equal(segments, localeOffsets.size);
  }
  assert.deepEqual(fdStats, [[1, 980936], [0, 982344]]);
  const chunks = Math.ceil(length / 65536);
  assert.deepEqual(trace, [0, 1, 4, 6, 6, ...Array(chunks).fill([9, 10]).flat(), 9]);
  assert.deepEqual(stops, [THUNK_RETURN, ARGV, COPIED, ITERATE, COMPONENT, LOOKUP, DISPATCH, VECTOR, APPLET,
    PREHEADER, ...Array(chunks + 1).fill(READ), DROP, TAIL, FREE_NAME, MAIN_RESULT, SHUTDOWN, RELEASE, RETURN]);
  check('finished');
  assert.equal(view().getUint8(1623768), 3, 'shutdown completed');
  assert.deepEqual(Buffer.concat(output), input);
  if (startupDir) writeFileSync(join(startupDir, length + '.final'), Buffer.from(memory.buffer), { flag: 'wx' });
  return { length, trace, iterator, args, writer: initialWriter, afterFree,
    ...(inspectApplet ? { startupCalls: observed.slice(0, startupCalls.length),
      appletCalls: observed.slice(startupCalls.length), fdStats } : {}) };
}

const session = new Session();
session.connect();
const post = promisify(session.post.bind(session));
try {
  await post('Debugger.enable');
  let scriptId;
  session.on('Debugger.scriptParsed', ({ params }) => {
    if (params.scriptLanguage === 'WebAssembly') scriptId = params.scriptId;
  });
  const mod = new WebAssembly.Module(bytes);
  assert.ok(scriptId, 'V8 did not report the Wasm script');
  for (const columnNumber of offsets) {
    const location = { scriptId, lineNumber: 0, columnNumber };
    const { actualLocation } = await post('Debugger.setBreakpoint', { location });
    assert.deepEqual(actualLocation, location);
  }
  const observations = [0, 1, 65535, 65536, 65537, 131072].map(n => run(mod, n));
  console.log(JSON.stringify({ digest, node: process.version, evidence: 'runtime only',
    preheaderHeapWords: heapWords.length,
    ...(inspectApplet ? { localeLoadChecks: locale.count, localeMemoryComparisons: localeOffsets.size,
      helperMemoryComparisons: 16,
      flagLoadChecks: flagChecks.length, flagMemoryComparisons: 13,
      appletLoadPremises: applet.count, appletMemoryComparisons: applet.regions.size } : {}),
    wholeMemoryChecks: ['publishArguments', 'copyName', 'pathFrame', 'pathComponent', 'selectUtility', 'reserveDispatch', 'dispatchMemory', 'dropMem', 'beforeFree', 'finished'],
    observations }, null, 2));
} finally {
  session.disconnect();
}
