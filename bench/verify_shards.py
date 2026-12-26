"""Decide whether shards of a Lean export may stand in for the whole export.

  python3 bench/verify_shards.py ORIGINAL SHARD [SHARD ...]
  python3 bench/verify_shards.py --hashes EXPORT      (print the hash of each declaration)

This file is trusted; the splitter that wrote the shards is not. It imports nothing from
this repository. docs/ADOPTION.md ("Checking the export in shards") gives the argument.

`Index(original)` reads the full export and gives every declaration a SHA-256 hash of its
whole content: names, universe levels and expressions are hashed as trees, so numbering
does not matter. The names of bound variables and their brackets are left out: they mean
nothing, and the exporter writes only one of two terms that differ in nothing else. It also requires that a declaration refers only to earlier declarations,
that every axiom is one of Lean's three standard ones, and that these and everything their
types mention are the declarations of Lean's own library, by hash and not only by name.
`check(index, shard)` accepts a shard only if

* every declaration in it that is not an assumption is hash-equal to the original;
* every assumption is one of Lean's three standard axioms, hash-equal to the original, or a
  theorem of the original with exactly its name, universe parameters and type;
* declarations keep the original order and none occurs twice.

`cover(index, results)` requires that the shards together really check every declaration.
"""
from array import array
from hashlib import sha256
import json
import re
import sys

STANDARD = ('propext', 'Classical.choice', 'Quot.sound')
# What Lean 4.37.1 really declares under these names: the content hash of each whole record
# (for an inductive type: with its constructors and recursor). An axiom means what its type
# says, so the list also has every declaration that the three types mention, directly or not.
# It is closed: these ten refer to nothing outside it. To recompute it, with the `lean` of
# lean/lean-toolchain first on PATH:
#   leanexport Init -- propext Classical.choice Quot.sound > axioms.export
#   python3 bench/verify_shards.py --hashes axioms.export
PINNED = {
    'propext': '42d21cd039d862193061efa9c99d8020fb814c22635507c57b2bdd3150a4aaba',
    'Classical.choice':
        '3d9333928b74cc52a6b8d48695052be3b11792fe88ac4d55214dacbd9b393d39',
    'Quot.sound':
        '4f965c08aea27d20f870d1f6278756e4c618d1a82812f6b88e53624d130aa4c5',
    'Eq': 'c1f3362d04225ac22fb4a72e89c3a1b840c1cdb1956b88cd84970551e46cd33c',
    'Iff': '8db04fac017e4ba99223fdbac729e0b5761a5b8ae4f95ea37bce96540dd12f97',
    'Nonempty': '939b59a55a2de987abefc78e7bccacc6643869247d2248b66b81048682505be9',
    'Quot': 'cc64db8f18c38ef17b57a768bd54c995e870794bd08b21c363b4d1c1d9b3b06e',
    'Quot.mk': '66b1dd1ef34944a919856f45d7f2642e005c3cd6fb9c07823f34e4ea9e609fc7',
    'Quot.lift':
        'b9d672d2847a3e47bef5ae5d834ed4e0e6eea7fec7310ea7939ca1994dc0a236',
    'Quot.ind': 'f65d29f8d2ca4bf4ac25177324e6823f8ac28e562fa283f0917951fdc7c6d836',
}
TEXT, INT, BOOL, IDS = 'text', 'int', 'bool', 'ids'
NAME, LEVEL, EXPR, NAMES, LEVELS = 'name', 'level', 'expr', 'names', 'levels'

# The exact fields of every record of export format 3.1.0. Anything else is refused.
NAME_FORMS = {'str': {'pre': NAME, 'str': TEXT}, 'num': {'pre': NAME, 'i': INT}}
LEVEL_FORMS = {'succ': LEVEL, 'max': LEVELS, 'imax': LEVELS, 'param': NAME}
BINDER = {'name': NAME, 'type': EXPR, 'body': EXPR, 'binderInfo': TEXT}
EXPR_FORMS = {
    'bvar': INT, 'sort': LEVEL, 'natVal': TEXT, 'strVal': TEXT,
    'const': {'name': NAME, 'us': LEVELS}, 'app': {'fn': EXPR, 'arg': EXPR},
    'lam': BINDER, 'forallE': BINDER,
    'letE': {'name': NAME, 'type': EXPR, 'value': EXPR, 'body': EXPR, 'nondep': BOOL},
    'proj': {'typeName': NAME, 'idx': INT, 'struct': EXPR},
}
SIGNATURE = {'name': NAME, 'levelParams': NAMES, 'type': EXPR}
DECL_FORMS = {
    'axiom': {**SIGNATURE, 'isUnsafe': BOOL},
    'thm': {**SIGNATURE, 'value': EXPR, 'all': NAMES},
    'def': {**SIGNATURE, 'value': EXPR, 'all': NAMES, 'hints': 'hints', 'safety': TEXT},
    'opaque': {**SIGNATURE, 'value': EXPR, 'all': NAMES, 'isUnsafe': BOOL},
    'quot': {**SIGNATURE, 'kind': TEXT},
}
TYPE = {**SIGNATURE, 'numParams': INT, 'numIndices': INT, 'all': NAMES, 'ctors': NAMES,
        'numNested': INT, 'isRec': BOOL, 'isReflexive': BOOL, 'isUnsafe': BOOL}
CTOR = {**SIGNATURE, 'induct': NAME, 'cidx': INT, 'numParams': INT, 'numFields': INT, 'isUnsafe': BOOL}
REC = {**SIGNATURE, 'all': NAMES, 'numParams': INT, 'numIndices': INT, 'numMotives': INT,
       'numMinors': INT, 'rules': 'rules', 'k': BOOL, 'isUnsafe': BOOL}
RULE = {'ctor': NAME, 'nfields': INT, 'rhs': EXPR}
# What a binder carries for the reader only. Lean's `Expr` equality ignores it, and the exporter
# merges equal terms, so `Iff : (a b : Prop) → Prop` becomes `(a a : Prop) → Prop` after `Not`.
DECORATION = {'name', 'binderInfo'}
BRACKETS = ('default', 'implicit', 'strictImplicit', 'instImplicit')
APP = re.compile(rb'\{"app":\{"arg":(0|[1-9][0-9]*),"fn":(0|[1-9][0-9]*)\},"ie":(0|[1-9][0-9]*)\}\n')
UNKNOWN = 0x7fffffff


class Refused(ValueError):
    """The file is not an acceptable export or shard."""


def refuse(condition, reason):
    if condition:
        raise Refused(reason)


def unique(pairs):
    out = dict(pairs)
    refuse(len(out) != len(pairs), 'a record repeats a field')
    return out


def one(rec):
    refuse(len(rec) != 1, f'unexpected fields {sorted(rec)}')
    return next(iter(rec.items()))


def scan_order(path):
    """Read only the names and declaration records: which declaration defines a name?"""
    names, owner, count = [sha256(b'anonymous').digest()], {}, 0
    with open(path, 'rb') as f:
        for line in f:
            head = line[:6]
            if head == b'{"in":':
                kind, val = one({k: v for k, v in json.loads(line).items() if k != 'in'})
                names.append(name_hash(names, kind, val))
            elif head[:4] in (b'{"ax', b'{"th', b'{"de', b'{"op', b'{"qu', b'{"in'):
                kind, rec = one(json.loads(line))
                for part in ([rec] if kind != 'inductive' else rec['types'] + rec['ctors'] + rec['recs']):
                    refuse(names[part['name']] in owner, 'a name is declared twice')
                    owner[names[part['name']]] = count
                count += 1
    return owner


def name_hash(names, kind, val):
    text = str(val['i']) if kind == 'num' else val['str']
    return sha256(b'name ' + kind.encode() + names[val['pre']] + text.encode()).digest()


def pinned():
    """Name hash -> required content hash, for PINNED."""
    out = {}
    for text, content in PINNED.items():
        chain = [sha256(b'anonymous').digest()]
        for part in text.split('.'):
            chain.append(name_hash(chain, 'str', {'pre': len(chain) - 1, 'str': part}))
        out[chain[-1]] = bytes.fromhex(content)
    return out


class Reader:
    """Hash every record of one file. `order` maps a name hash to its place in the original."""

    def __init__(self, path, order):
        self.order = order
        self.names = [sha256(b'anonymous').digest()]
        self.text = ['']
        self.levels = [sha256(b'level zero').digest()]
        self.exprs = bytearray()            # 32 bytes for each expression
        self.last = array('i')              # latest declaration an expression refers to
        self.meta = None
        self.decls = []                     # dict(kind, name, hash, signature, refers, size)
        self.literal = {}
        file_hash = sha256()
        with open(path, 'rb') as f:
            for line in f:
                file_hash.update(line)
                app = APP.fullmatch(line)
                if app:
                    self.application(int(app[1]), int(app[2]), int(app[3]))
                else:
                    self.record(line)
        self.sha256 = file_hash.hexdigest()
        self.expressions = len(self.last)
        del self.exprs, self.last

    # Expressions. Every reference must point backwards, so hashes are well founded.
    def application(self, arg, fn, i):
        last = self.last
        n = len(last)
        if arg >= n or fn >= n or i != n:
            raise Refused('an expression refers forwards or is misnumbered')
        e = self.exprs
        e += sha256(b'app' + e[32 * fn:32 * fn + 32] + e[32 * arg:32 * arg + 32]).digest()
        a, b = last[fn], last[arg]
        last.append(a if a > b else b)

    def record(self, line):
        refuse(not line.endswith(b'\n'), 'truncated file')
        rec = json.loads(line, object_pairs_hook=unique)
        if self.meta is None:
            refuse(set(rec) != {'meta'}, 'the first record must be the format header')
            self.meta = json.dumps(rec, sort_keys=True)
            return
        for key, forms, add in (('ie', EXPR_FORMS, self.expression), ('in', NAME_FORMS, self.name),
                                ('il', LEVEL_FORMS, self.level)):
            if key in rec:
                i = rec.pop(key)
                kind, val = one(rec)
                refuse(kind not in forms, f'unknown record {kind}')
                add(kind, val, i)
                return
        self.declaration(*one(rec))

    def name(self, kind, val, i):
        refuse(type(i) is not int or i != len(self.names), 'a name is misnumbered')
        self.fields(val, NAME_FORMS[kind])
        self.names.append(name_hash(self.names, kind, val))
        head = self.text[val['pre']]
        self.text.append((head + '.' if head else '') + str(val['i'] if kind == 'num' else val['str']))

    def level(self, kind, val, i):
        refuse(type(i) is not int or i != len(self.levels), 'a level is misnumbered')
        refuse(kind in ('max', 'imax') and (type(val) is not list or len(val) != 2), 'malformed level')
        self.levels.append(sha256(b'level ' + kind.encode() + self.field(val, LEVEL_FORMS[kind])[0]).digest())

    def expression(self, kind, val, i):
        refuse(type(i) is not int or i != len(self.last), 'an expression is misnumbered')
        form = EXPR_FORMS[kind]
        if kind == 'app':
            self.fields(val, form)
            self.application(val['arg'], val['fn'], i)
            return
        skip = DECORATION if kind in ('lam', 'forallE', 'letE') else ()
        content, last = self.fields(val, form, skip) if type(form) is dict else self.field(val, form)
        refuse('binderInfo' in form and val['binderInfo'] not in BRACKETS, 'unknown kind of binder')
        if kind == 'const':
            last = self.place(val['name'])
        elif kind == 'proj':
            last = max(last, self.place(val['typeName']))
        elif kind == 'natVal':
            refuse(not re.fullmatch('0|[1-9][0-9]*', val), 'malformed number')
            last = self.builtin('Nat')
        elif kind == 'strVal':
            last = self.builtin('String')
        self.exprs += sha256(b'expr ' + kind.encode() + content).digest()
        self.last.append(last)

    def place(self, name):
        return self.order.get(self.names[name], UNKNOWN)

    def builtin(self, text):
        if text not in self.literal:
            root = sha256(b'anonymous').digest()
            self.literal[text] = self.order.get(sha256(b'name str' + root + text.encode()).digest(), UNKNOWN)
        return self.literal[text]

    def field(self, val, form):
        """Unambiguous bytes for one field, and the latest declaration it refers to."""
        kind = type(val)
        if form is EXPR:
            refuse(kind is not int or not 0 <= val < len(self.last), 'an expression refers forwards')
            return bytes(self.exprs[32 * val:32 * val + 32]), self.last[val]
        if form is NAME or form is LEVEL:
            table = self.names if form is NAME else self.levels
            refuse(kind is not int or not 0 <= val < len(table), 'a name or level refers forwards')
            return table[val], -1
        if form is NAMES or form is LEVELS:
            refuse(kind is not list, 'expected a list')
            item = NAME if form is NAMES else LEVEL
            return b'%d:' % len(val) + b''.join(self.field(v, item)[0] for v in val), -1
        if form is TEXT:
            refuse(kind is not str, 'expected text')
            data = val.encode()
            return b'%d:' % len(data) + data, -1
        if form is INT:
            refuse(kind is not int or val < 0, 'expected a natural number')
            return b'%d;' % val, -1
        if form is BOOL:
            refuse(kind is not bool, 'expected true or false')
            return b'1' if val else b'0', -1
        if form == 'hints':
            if kind is dict:
                refuse(set(val) != {'regular'}, 'malformed hints')
                return b'regular' + self.field(val['regular'], INT)[0], -1
            refuse(val not in ('opaque', 'abbrev'), 'malformed hints')
            return val.encode() + b';', -1
        refuse(form != 'rules' or kind is not list, 'malformed rules')
        done = [self.fields(r, RULE) for r in val]
        return b'%d:' % len(val) + b''.join(c for c, _ in done), max([-1, *(m for _, m in done)])

    def fields(self, rec, form, skip=()):
        refuse(type(rec) is not dict or rec.keys() != form.keys(), 'missing or unexpected fields')
        content, last = b'', -1
        for key in form:
            part, seen = self.field(rec[key], form[key])
            if key not in skip:
                content += part
            if seen > last:
                last = seen
        return content, last

    def declaration(self, kind, rec):
        if kind == 'inductive':
            refuse(type(rec) is not dict or rec.keys() != {'types', 'ctors', 'recs'}
                   or any(type(v) is not list for v in rec.values()) or not rec['types'],
                   'malformed inductive block')
            parts = [(key, r, *self.fields(r, form)) for key, form in
                     (('types', TYPE), ('ctors', CTOR), ('recs', REC)) for r in rec[key]]
            content = b''.join(key.encode() + c for key, _, c, _ in parts)
            last = max(m for *_, m in parts)
            recs = [r for _, r, _, _ in parts]
        else:
            refuse(kind not in DECL_FORMS, f'unknown record {kind}')
            content, last = self.fields(rec, DECL_FORMS[kind])
            recs = [rec]
        refuse(any(r.get('isUnsafe') for r in recs) or rec.get('safety', 'safe') != 'safe',
               'unsafe declaration')
        # The part a stub must preserve: name, universe parameters and type.
        signature = sha256(self.fields({k: recs[0][k] for k in SIGNATURE}, SIGNATURE)[0]).digest()
        self.decls.append(dict(kind=kind, name=self.names[recs[0]['name']], text=self.text[recs[0]['name']],
                               names=[self.names[r['name']] for r in recs], size=len(recs), last=last,
                               hash=sha256(kind.encode() + b' ' + content).digest(), signature=signature))


class Index:
    """The whole original export."""

    def __init__(self, path):
        order = scan_order(path)
        read = Reader(path, order)
        self.sha256, self.meta, self.decls = read.sha256, read.meta, read.decls
        self.expressions, self.order = read.expressions, order
        pins = pinned()
        for i, d in enumerate(self.decls):
            refuse(any(order.get(n) != i for n in d['names']), 'inconsistent declaration order')
            # Only an inductive block may mention itself (its constructors do).
            refuse(d['last'] >= i + (d['kind'] == 'inductive'),
                   f'{d["text"]} refers to itself, to a later declaration or to an unknown name')
            # By name hash: the printed name does not tell «Quot.sound» from Quot.sound.
            refuse(d['kind'] == 'axiom' and d['name'] not in pins, f'nonstandard axiom {d["text"]}')
            refuse(any(pins.get(n, d['hash']) != d['hash'] for n in d['names']),
                   f'{d["text"]} is not the declaration of that name in Lean\'s library')

    def theorems(self, namespace):
        return sum(d['kind'] == 'thm' and d['text'].split('.')[0] == namespace for d in self.decls)


def check(index, path):
    """Which original declarations does this file really contain, and what does it assume?"""
    read = Reader(path, index.order)
    refuse(read.meta != index.meta, 'different format header')
    checked, stubs, previous = [], [], -1
    for d in read.decls:
        i = index.order.get(d['name'])
        refuse(i is None, f'{d["text"]} is not in the original export')
        original = index.decls[i]
        refuse(i <= previous, f'{d["text"]} is repeated or out of order')
        previous = i
        if d['kind'] == 'axiom' and original['kind'] != 'axiom':
            refuse(original['kind'] != 'thm', f'{d["text"]} is assumed but is not a theorem')
            refuse(d['signature'] != original['signature'], f'the assumption {d["text"]} differs from the theorem')
            stubs.append(i)
        else:
            refuse(d['hash'] != original['hash'], f'{d["text"]} differs from the original')
            checked.append(i)
    return dict(shard_sha256=read.sha256, export_sha256=index.sha256, checked=checked,
                assumed=[index.decls[i]['text'] for i in stubs], stubs=len(stubs),
                declarations=sum(d['size'] for d in read.decls), expressions=read.expressions)


def cover(index, results):
    """`results` are the accepted shards. Return counts, or refuse if anything is left out."""
    seen = bytearray(len(index.decls))
    for r in results:
        refuse(r['export_sha256'] != index.sha256, 'a shard of a different export')
        for i in r['checked']:
            refuse(type(i) is not int or not 0 <= i < len(seen), 'malformed shard result')
            seen[i] = 1
    missing = [d['text'] for i, d in enumerate(index.decls) if not seen[i]]
    refuse(missing, f'{len(missing)} declarations were never checked, for example {missing[:5]}')
    kinds = {}
    for d in index.decls:
        kinds[d['kind']] = kinds.get(d['kind'], 0) + 1
    return dict(sorted(kinds.items()))


if __name__ == '__main__':
    try:
        if sys.argv[1] == '--hashes':
            for d in Reader(sys.argv[2], scan_order(sys.argv[2])).decls:
                print(d['hash'].hex(), d['kind'], d['text'])
            sys.exit()
        index = Index(sys.argv[1])
        done = [check(index, p) for p in sys.argv[2:]]
        print(cover(index, done))
    except Refused as exc:
        sys.exit(f'refused: {exc}')
