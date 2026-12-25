"""Cut one Lean export into smaller exports that Nanoda can check one at a time.

This file is NOT trusted. A shard keeps the declarations with index lo..hi of the
original export and everything they need. Theorems outside lo..hi are written as
axioms with the same name, universe parameters and type (a stub); definitions,
opaques, inductives and quotients always keep their real values.
bench/verify_shards.py, which shares no code with this file, decides whether a shard
is acceptable.
"""
from array import array
import json
import mmap

# Nanoda looks these names up itself (literals and fast arithmetic), so a shard
# must hold them whenever the original does, or it could reduce terms differently.
BUILTIN = '''eagerReduce Quot Quot.mk Quot.lift Quot.ind String String.ofList Nat Nat.add Nat.sub Nat.mul
Nat.pow Nat.mod Nat.div Nat.beq Nat.ble Nat.gcd Nat.xor Nat.land Nat.lor Nat.shiftLeft Nat.shiftRight
Bool Char Char.ofNat List'''.split()
EXPR = (b'ap', b'bv', b'co', b'fo', b'ie', b'md')
CHILDREN = {'app': ('fn', 'arg'), 'lam': ('type', 'body'), 'forallE': ('type', 'body'),
            'letE': ('type', 'value', 'body'), 'proj': ('struct',)}


def dumps(obj):
    return json.dumps(obj, separators=(',', ':'), ensure_ascii=False, sort_keys=True)


def members(kind, rec):
    if kind == 'inductive':
        return [*rec['types'], *rec['ctors'], *rec['recs']]
    return [rec]


class Export:
    """Offsets of every record. Expressions are parsed only when a shard needs them."""

    def __init__(self, path):
        self.file = open(path, 'rb')
        self.data = mmap.mmap(self.file.fileno(), 0, access=mmap.ACCESS_READ)
        self.offset = array('Q')            # expression id -> start of its line
        self.names, self.levels, self.meta = [None], [None], None
        self.decls = []                     # (kind, record)
        self.weight = array('Q')            # number of expressions first used by it
        at, before = 0, 0
        for line in iter(self.data.readline, b''):
            tag = line[2:4]
            if tag in EXPR:
                self.offset.append(at)
            else:
                rec = json.loads(line)
                if 'in' in rec:
                    self.names.append(rec)
                elif 'il' in rec:
                    self.levels.append(rec)
                elif 'meta' in rec:
                    self.meta = line
                else:
                    (kind, val), = rec.items()
                    self.decls.append((kind, val))
                    self.weight.append(len(self.offset) - before)
                    before = len(self.offset)
            at += len(line)
        self.owner = {m['name']: i for i, (k, r) in enumerate(self.decls) for m in members(k, r)}
        self.text = {}
        self.builtin = [i for i in range(len(self.decls))
                        if any(self.name(m['name']) in BUILTIN for m in members(*self.decls[i]))]

    def close(self):
        self.data.close()
        self.file.close()

    def name(self, i):
        """Dotted form, for people and for the built-in list only."""
        if i == 0:
            return ''
        if i not in self.text:
            rec = self.names[i]
            part = rec.get('str') or rec['num']
            head = self.name(part['pre'])
            last = str(part.get('str', part.get('i')))
            self.text[i] = head + '.' + last if head else last
        return self.text[i]

    def title(self, d):
        kind, rec = self.decls[d]
        return self.name(members(kind, rec)[0]['name'])

    def expr(self, i):
        self.data.seek(self.offset[i])
        rec = json.loads(self.data.readline())
        if rec.pop('ie') != i:
            raise ValueError(f'expression {i} is not where it should be')
        (kind, val), = rec.items()
        return kind, val

    def plan(self, count, overhead=200):
        """Consecutive ranges of about equal size. Neighbours share dependencies."""
        cost = [w + overhead for w in self.weight]
        total, out, lo, acc = sum(cost), [], 0, 0
        for i, c in enumerate(cost):
            acc += c
            if acc * count >= total * (len(out) + 1) or i == len(cost) - 1:
                out.append([lo, i + 1])
                lo = i + 1
        return out

    def closure(self, targets, real):
        """Declarations and expressions a shard needs. `real(d)`: keep theorem d's proof."""
        seen, exprs, todo = set(), set(), []
        stubs, queue = set(), list(targets) + self.builtin
        targets = set(targets)
        while queue:
            d = queue.pop()
            if d in seen:
                continue
            seen.add(d)
            kind, rec = self.decls[d]
            for m in members(kind, rec):
                todo.append(m['type'])
                todo.extend(r['rhs'] for r in m.get('rules', ()))
            if kind == 'thm' and d not in targets and not real(d):
                stubs.add(d)
            elif 'value' in rec:
                todo.append(rec['value'])
            while todo:
                e = todo.pop()
                if e in exprs:
                    continue
                exprs.add(e)
                kind, val = self.expr(e)
                if kind == 'const':
                    queue.append(self.owner[val['name']])
                elif kind in CHILDREN:
                    todo.extend(val[k] for k in CHILDREN[kind])
                    if kind == 'proj':
                        queue.append(self.owner[val['typeName']])
        return sorted(seen), stubs, sorted(exprs)

    def write(self, targets, path, real=lambda d: False):
        """Write one shard. Returns counts for the log; nobody relies on them."""
        decls, stubs, exprs = self.closure(targets, real)
        names, levels, new = {0: 0}, {0: 0}, {}

        def name(i):
            todo = [i]
            while todo:
                j = todo[-1]
                if j in names:
                    todo.pop()
                    continue
                kind = 'str' if 'str' in self.names[j] else 'num'
                part = self.names[j][kind]
                if part['pre'] not in names:
                    todo.append(part['pre'])
                    continue
                names[j] = len(names)
                out.write(dumps({'in': names[j], kind: {**part, 'pre': names[part['pre']]}}) + '\n')
            return names[i]

        def level(i):
            if i not in levels:
                rec = dict(self.levels[i])
                rec.pop('il')
                (kind, val), = rec.items()
                if kind == 'param':
                    val = name(val)
                elif kind == 'succ':
                    val = level(val)
                else:
                    val = [level(v) for v in val]
                levels[i] = len(levels)
                out.write(dumps({'il': levels[i], kind: val}) + '\n')
            return levels[i]

        param = {rec['param']: i for i, rec in enumerate(self.levels) if rec and 'param' in rec}

        def member(m):
            m = {**m, 'name': name(m['name']), 'levelParams': [name(n) for n in m['levelParams']],
                 'type': new[m['type']]}
            for key in ('all', 'ctors'):
                if key in m:
                    m[key] = [name(n) for n in m[key]]
            if 'induct' in m:
                m['induct'] = name(m['induct'])
            if 'value' in m:
                m['value'] = new[m['value']]
            if 'rules' in m:
                m['rules'] = [{**r, 'ctor': name(r['ctor']), 'rhs': new[r['rhs']]} for r in m['rules']]
            return m

        with open(path, 'w', encoding='utf-8', newline='\n') as out:
            out.write(self.meta.decode())
            for d in decls:
                for m in members(*self.decls[d]):
                    for n in m['levelParams']:
                        level(param[n])
            for i, e in enumerate(exprs):
                kind, val = self.expr(e)
                new[e] = i
                if kind == 'const':
                    val = {'name': name(val['name']), 'us': [level(u) for u in val['us']]}
                elif kind == 'sort':
                    val = level(val)
                elif kind in CHILDREN:
                    for key in CHILDREN[kind]:
                        val[key] = new[val[key]]
                    for key in ('name', 'typeName'):
                        if key in val:
                            val[key] = name(val[key])
                out.write(dumps({'ie': i, kind: val}) + '\n')
            for d in decls:
                kind, rec = self.decls[d]
                if d in stubs:
                    rec = {k: rec[k] for k in ('name', 'levelParams', 'type')}
                    line = {'axiom': {**member(rec), 'isUnsafe': False}}
                elif kind == 'inductive':
                    line = {kind: {k: [member(m) for m in v] for k, v in rec.items()}}
                else:
                    line = {kind: member(rec)}
                out.write(dumps(line) + '\n')
        return dict(declarations=len(decls), stubs=len(stubs), expressions=len(exprs))
