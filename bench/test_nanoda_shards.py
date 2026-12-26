"""Shards of an export: the split, the independent verifier and every way to cheat it.

Run with python3 -m unittest bench.test_nanoda_shards. With LEAN_BIN set, the pinned
Nanoda also checks the good shards and refuses the false ones.
"""
import json
import os
from pathlib import Path
import signal
import subprocess
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from bench import nanoda, nanoda_shards, split_export, verify_shards

HEADER = {'meta': {'exporter': {'name': 'lean4export', 'version': '3.1.0'}, 'format': {'version': '3.1.0'},
                   'lean': {'githash': '', 'version': '4.37.1'}}}


def line(rec):
    return json.dumps(rec, separators=(',', ':'), sort_keys=True)


class Writer:
    """A small export written by hand, record by record."""

    def __init__(self):
        self.lines, self.names, self.exprs = [line(HEADER)], {'': 0}, {}
        self.lines.append(line({'il': 1, 'succ': 0}))

    def name(self, text):
        if text not in self.names:
            pre, _, last = text.rpartition('.')
            pre = self.name(pre)
            self.names[text] = len(self.names)
            self.lines.append(line({'in': self.names[text], 'str': {'pre': pre, 'str': last}}))
        return self.names[text]

    def expr(self, kind, val):
        key = line({kind: val})
        if key not in self.exprs:
            self.exprs[key] = len(self.exprs)
            self.lines.append(line({'ie': self.exprs[key], kind: val}))
        return self.exprs[key]

    def const(self, text):
        return self.expr('const', {'name': self.name(text), 'us': []})

    def bind(self, kind, type, body):
        return self.expr(kind, {'name': self.name('x'), 'type': type, 'body': body, 'binderInfo': 'default'})

    def app(self, fn, *args):
        for arg in args:
            fn = self.expr('app', {'fn': fn, 'arg': arg})
        return fn

    def declare(self, kind, text, type, value=None, **extra):
        rec = {'name': self.name(text), 'levelParams': [], 'type': type, **extra}
        if value is not None:
            rec.update(value=value, all=[self.name(text)])
        if kind == 'def':
            rec.update(hints={'regular': 1}, safety='safe')
        if kind == 'axiom':
            rec.update(isUnsafe=False)
        self.lines.append(line({kind: rec}))


def example(ns='T'):
    """def Imp a b := a → b;  T.id, T.const, T.use (from T.id), T.last (from T.use), all true."""
    w = Writer()
    prop = w.expr('sort', 0)
    v = [w.expr('bvar', i) for i in range(4)]
    w.declare('def', 'Imp', w.bind('forallE', prop, w.bind('forallE', prop, prop)),
              w.bind('lam', prop, w.bind('lam', prop, w.bind('forallE', v[1], v[1]))))
    imp = w.const('Imp')
    self_imp = w.app(imp, v[0], v[0])
    all_self = w.bind('forallE', prop, self_imp)
    w.declare('thm', ns + '.id', all_self, w.bind('lam', prop, w.bind('lam', v[0], v[0])))
    w.declare('thm', ns + '.const', w.bind('forallE', prop, w.app(imp, v[0], w.app(imp, v[0], v[0]))),
              w.bind('lam', prop, w.bind('lam', v[0], w.bind('lam', v[1], v[1]))))
    w.declare('thm', ns + '.use', w.bind('forallE', prop, w.app(imp, self_imp, self_imp)),
              w.bind('lam', prop, w.bind('lam', self_imp, w.app(w.const(ns + '.id'), v[1]))))
    w.declare('thm', ns + '.last', all_self,
              w.bind('lam', prop, w.app(w.const(ns + '.use'), v[0], w.app(w.const(ns + '.id'), v[0]))))
    return w.lines


def edit(lines, pick, change):
    """Change the one record that `pick` selects. A change to None drops the record."""
    out, hits = [], 0
    for text in lines:
        rec = json.loads(text)
        if pick(rec):
            hits += 1
            rec = change(rec)
            if rec is None:
                continue
            text = rec if isinstance(rec, str) else line(rec)
        out.append(text)
    assert hits == 1, hits
    return out


class Base(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.tmp = Path(tmp.name)
        self.original = self.save('original', example())
        self.export = split_export.Export(self.original)
        self.addCleanup(self.export.close)
        self.index = verify_shards.Index(self.original)

    def save(self, name, lines):
        path = self.tmp / name
        path.write_text('\n'.join(lines) + '\n')
        return path

    def shard(self, lo, hi, **opts):
        path = self.tmp / f'{lo}-{hi}'
        self.export.write(range(lo, hi), path, **opts)
        return path

    def read(self, path):
        return path.read_text().splitlines()

    def refused(self, lines, reason):
        with self.assertRaisesRegex(verify_shards.Refused, reason):
            verify_shards.check(self.index, self.save('bad', lines))

    def names_of(self, lines):
        """Name number -> dotted text, to find records in a shard."""
        text = {0: ''}
        for rec in map(json.loads, lines):
            if 'in' in rec:
                head = text[rec['str']['pre']]
                text[rec['in']] = (head + '.' if head else '') + rec['str']['str']
        return text

    def is_decl(self, lines, kind, name):
        text = self.names_of(lines)
        return lambda rec: kind in rec and text[rec[kind]['name']] == name


class ShardTests(Base):
    def test_split_verifies_and_covers(self):
        results = [verify_shards.check(self.index, self.shard(i, i + 1)) for i in range(5)]
        self.assertEqual([r['assumed'] for r in results], [[], [], [], ['T.id'], ['T.id', 'T.use']])
        self.assertEqual([r['checked'] for r in results], [[0], [0, 1], [0, 2], [0, 3], [0, 4]])
        self.assertEqual([r['declarations'] for r in results], [1, 2, 2, 3, 4])
        self.assertEqual(verify_shards.cover(self.index, results), {'def': 1, 'thm': 4})
        self.assertEqual(self.index.theorems('T'), 4)

    def test_plan_is_a_partition(self):
        for count in range(1, 9):
            ranges = self.export.plan(count)
            self.assertEqual([i for lo, hi in ranges for i in range(lo, hi)], list(range(5)))

    def test_kept_proofs_are_not_assumed(self):
        result = verify_shards.check(self.index, self.shard(4, 5, real=lambda d: True))
        self.assertEqual((result['assumed'], result['checked']), ([], [0, 1, 3, 4]))

    def test_numbering_does_not_matter_but_content_does(self):
        whole = verify_shards.check(self.index, self.original)
        self.assertEqual(whole['checked'], [0, 1, 2, 3, 4])
        other = verify_shards.Index(self.shard(3, 4, real=lambda d: True))
        self.assertEqual([d['hash'] for d in other.decls], [self.index.decls[i]['hash'] for i in (0, 1, 3)])

    # Every check of the verifier has an attack that only it stops.
    def test_wrong_stub_type(self):
        lines = self.read(self.shard(4, 5))
        types = {json.loads(t)['axiom']['type'] for t in lines if t.startswith('{"axiom"')}
        pick = self.is_decl(lines, 'axiom', 'T.id')
        other = next(t for t in types if not any(pick(json.loads(x)) and json.loads(x)['axiom']['type'] == t
                                                 for x in lines))
        self.refused(edit(lines, pick, lambda r: {'axiom': {**r['axiom'], 'type': other}}),
                     'the assumption T.id differs from the theorem')

    def test_stub_with_other_universe_parameters(self):
        lines = self.read(self.shard(4, 5))
        self.refused(edit(lines, self.is_decl(lines, 'axiom', 'T.id'),
                          lambda r: {'axiom': {**r['axiom'], 'levelParams': [1]}}),
                     'the assumption T.id differs from the theorem')

    def test_definition_cannot_be_assumed(self):
        lines = self.read(self.shard(1, 2))
        keep = ('name', 'levelParams', 'type')
        self.refused(edit(lines, self.is_decl(lines, 'def', 'Imp'),
                          lambda r: {'axiom': {**{k: r['def'][k] for k in keep}, 'isUnsafe': False}}),
                     'Imp is assumed but is not a theorem')

    def test_new_axiom(self):
        lines = self.read(self.shard(1, 2))
        n = max(self.names_of(lines))
        lines += [line({'in': n + 1, 'str': {'pre': 0, 'str': 'cheat'}}),
                  line({'axiom': {'name': n + 1, 'levelParams': [], 'type': 0, 'isUnsafe': False}})]
        self.refused(lines, 'cheat is not in the original export')

    def test_tampered_value_type_and_hints(self):
        lines = self.read(self.shard(3, 4))
        thm = self.is_decl(lines, 'thm', 'T.use')
        self.refused(edit(lines, thm, lambda r: {'thm': {**r['thm'], 'value': 0}}), 'T.use differs')
        self.refused(edit(lines, thm, lambda r: {'thm': {**r['thm'], 'type': 0}}), 'T.use differs')
        self.refused(edit(lines, self.is_decl(lines, 'def', 'Imp'),
                          lambda r: {'def': {**r['def'], 'hints': 'abbrev'}}), 'Imp differs')
        # A change deep inside a shared expression reaches the declaration's hash.
        self.refused(edit(lines, lambda r: r.get('bvar') == 1, lambda r: {**r, 'bvar': 3}), 'differs')

    def test_missing_theorem(self):
        results = [verify_shards.check(self.index, self.shard(i, i + 1)) for i in (0, 1, 3, 4)]
        with self.assertRaisesRegex(verify_shards.Refused, r"1 declarations were never checked.*'T.const'"):
            verify_shards.cover(self.index, results)
        # Assumed everywhere is not checked anywhere.
        results = [verify_shards.check(self.index, self.shard(i, i + 1)) for i in (0, 2, 3, 4)]
        with self.assertRaisesRegex(verify_shards.Refused, r"'T.id'"):
            verify_shards.cover(self.index, results)

    def test_result_of_another_export(self):
        result = verify_shards.check(self.index, self.original)
        with self.assertRaisesRegex(verify_shards.Refused, 'different export'):
            verify_shards.cover(self.index, [{**result, 'export_sha256': '0' * 64}])

    def test_order_and_repetition(self):
        lines = self.read(self.shard(4, 5))
        a, b = (next(i for i, t in enumerate(lines) if self.is_decl(lines, 'axiom', n)(json.loads(t)))
                for n in ('T.id', 'T.use'))
        lines[a], lines[b] = lines[b], lines[a]
        self.refused(lines, 'T.id is repeated or out of order')
        lines[a], lines[b] = lines[b], lines[a]
        self.refused(lines + [lines[a]], 'T.id is repeated')

    def test_circular_original(self):
        """If T.id were proved from T.use, assuming each for the other would prove nothing."""
        w = example()
        text = self.names_of(w)
        numbers = {v: k for k, v in text.items()}
        # T.id refers to T.last (declared later) through its own proof term.
        exprs = sum('"ie"' in t for t in w)
        at = next(i for i, t in enumerate(w) if self.is_decl(w, 'thm', 'T.id')(json.loads(t)))
        order = [t for t in w if '"in":' in t and '"str"' in t]
        rest = [t for t in w if t not in order]
        w = rest[:1] + order + rest[1:]
        at = next(i for i, t in enumerate(w) if self.is_decl(w, 'thm', 'T.id')(json.loads(t)))
        last = self.save('circular', w[:at] + w[at + 1:] + w[at:at + 1])
        with self.assertRaisesRegex(verify_shards.Refused, 'T.use refers to itself, to a later declaration'):
            verify_shards.Index(last)
        own = [line({'ie': exprs, 'const': {'name': numbers['T.last'], 'us': []}})]
        pick = self.is_decl(w, 'thm', 'T.last')
        self_proof = edit(w[:-1] + own + w[-1:], pick, lambda r: {'thm': {**r['thm'], 'value': exprs}})
        with self.assertRaisesRegex(verify_shards.Refused, 'T.last refers to itself'):
            verify_shards.Index(self.save('self', self_proof))

    def test_nonstandard_axiom_in_original(self):
        w = example()
        bad = edit(w, self.is_decl(w, 'thm', 'T.const'), lambda r: {'axiom': {
            **{k: r['thm'][k] for k in ('name', 'levelParams', 'type')}, 'isUnsafe': False}})
        with self.assertRaisesRegex(verify_shards.Refused, 'nonstandard axiom T.const'):
            verify_shards.Index(self.save('axiom', bad))

    def test_axiom_with_a_standard_name_only(self):
        w = Writer()
        w.declare('axiom', 'propext', w.bind('forallE', w.expr('sort', 0), w.expr('bvar', 0)))     # ∀ p : Prop, p
        with self.assertRaisesRegex(verify_shards.Refused, 'propext is not the declaration of that name'):
            verify_shards.Index(self.save('false', w.lines))
        # The one-component name «Quot.sound» prints like the real one.
        w = Writer()
        w.names['Quot.sound'] = 1
        w.lines.append(line({'in': 1, 'str': {'pre': 0, 'str': 'Quot.sound'}}))
        w.declare('axiom', 'Quot.sound', w.expr('sort', 0))
        with self.assertRaisesRegex(verify_shards.Refused, 'nonstandard axiom Quot.sound'):
            verify_shards.Index(self.save('false', w.lines))
        # propext would be false for an Iff that always holds.
        w = Writer()
        prop = w.expr('sort', 0)
        w.declare('def', 'Iff', w.bind('forallE', prop, w.bind('forallE', prop, prop)),
                  w.bind('lam', prop, w.bind('lam', prop, w.bind('forallE', w.expr('bvar', 0), w.expr('bvar', 1)))))
        with self.assertRaisesRegex(verify_shards.Refused, 'Iff is not the declaration of that name'):
            verify_shards.Index(self.save('false', w.lines))

    def test_names_of_bound_variables_mean_nothing(self):
        """A shard may name them differently. Everything else in a binder counts."""
        def change(**new):
            lines = self.read(self.shard(1, 2))
            at = next(i for i, t in enumerate(lines) if '"forallE"' in t)
            rec = json.loads(lines[at])
            old = dict(rec['forallE'])
            rec['forallE'].update({k: v(old[k]) for k, v in new.items()})
            self.assertNotEqual(rec['forallE'], old)
            return lines[:at] + [line(rec)] + lines[at + 1:]
        renamed = verify_shards.check(self.index, self.save('renamed', change(name=lambda n: 0, binderInfo=lambda b: 'implicit')))
        self.assertEqual(renamed['checked'], verify_shards.check(self.index, self.shard(1, 2))['checked'])
        self.refused(change(binderInfo=lambda b: 'other'), 'unknown kind of binder')
        self.refused(change(name=lambda n: 10 ** 6), 'refers forwards')
        self.refused(change(type=lambda t: 0 if t else 1), 'differs|forwards')

    def test_records_nanoda_could_read_differently(self):
        lines = self.read(self.shard(1, 2))
        thm = next(t for t in lines if t.startswith('{"thm"'))
        at = lines.index(thm)
        for text, reason in (
                (thm.replace('"value":', '"value":0,"value":'), 'repeats a field'),
                (thm[:-2] + ',"extra":1}}', 'missing or unexpected fields'),
                (thm[:-1] + ',"ie":7}', 'unknown record thm'),
                (thm.replace('"value":', '"value":1.0,"x":'), 'unexpected fields'),
                ('{"mystery":{}}', 'unknown record mystery')):
            with self.subTest(text=text):
                self.refused(lines[:at] + [text] + lines[at + 1:], reason)
        self.refused(lines[1:], 'format header')
        self.refused([lines[0].replace('4.37.1', '4.0.0')] + lines[1:], 'different format header')
        app = next(t for t in lines if t.startswith('{"app"'))
        at = lines.index(app)
        self.refused(lines[:at] + [app.replace('"fn":', '"fn":9')] + lines[at + 1:], 'refers forwards')
        self.refused(lines[:at] + lines[at + 1:], 'refers forwards|misnumbered')
        self.refused(edit(lines, self.is_decl(lines, 'def', 'Imp'),
                          lambda r: {'def': {**r['def'], 'safety': 'unsafe'}}), 'unsafe declaration')
        path = self.tmp / 'cut'
        path.write_bytes('\n'.join(lines).encode())
        with self.assertRaisesRegex(verify_shards.Refused, 'truncated'):
            verify_shards.check(self.index, path)

    def rows(self):
        rows = []
        for i in range(5):
            row = verify_shards.check(self.index, self.shard(i, i + 1))
            rows.append({**row, 'range': [i, i + 1], 'ok': True, 'rc': 0, 'export_bytes': 1, 't_check': 0.1,
                         'verified_declarations': row['declarations']})
        return rows

    def test_finish_needs_every_verdict(self):
        def finish(rows):
            return nanoda_shards.finish(self.index, json.loads(json.dumps(rows)), 'T')
        good = finish(self.rows())
        self.assertEqual((good['ok'], good['declarations'], good['namespace_theorems']), (True, 5, {'T': 4}))
        for change in ({'ok': False}, {'rc': 1}, {'rc': False}, {'declarations': 1}, {'declarations': None},
                       {'stopped': 'time'}):
            rows = self.rows()
            rows[4].update(change)
            with self.subTest(change=change), self.assertRaisesRegex(ValueError, 'was not accepted'):
                finish(rows)
        with self.assertRaisesRegex(verify_shards.Refused, 'never checked'):
            finish(self.rows()[:4])

    def test_limits_cut_shards_and_never_count_as_success(self):
        """A stopped or killed worker leads to smaller shards; a hopeless declaration to a failure."""
        real = os.getpid()

        def stand_in(lo, hi, keep, limits):
            self.assertNotEqual(os.getpid(), real)
            if lo <= 3 < hi and hi - lo > 1:
                os.kill(os.getpid(), signal.SIGKILL)
            stopped = {} if not lo <= 1 < hi else {'stopped': 'time'}
            return dict(range=[lo, hi], keep_proofs=keep, ok=not stopped, t_check=0, verified_declarations=1,
                        stubs=0, expressions=1, export_bytes=1, t_split=0, t_verify=0, **stopped)

        with patch.object(nanoda_shards, 'replay', stand_in):
            accepted, failed = nanoda_shards.check(self.original, self.tmp, (1, 1), 2, 1)
        self.assertEqual(sorted(r['range'] for r in accepted), [[0, 1], [2, 3], [3, 4], [4, 5]])
        self.assertEqual(failed, ['T.id'])

    def test_every_cut_is_smaller(self):
        """Also when the last declaration holds nearly all the size."""
        class Sizes:
            weight = [1, 5000, 1, 1, 9000]
        with patch.object(nanoda_shards, 'EXPORT', Sizes):
            self.assertEqual(nanoda_shards.pieces(0, 2, 4), [(0, 1), (1, 2)])
            for lo in range(4):
                for hi in range(lo + 2, 6):
                    cut = nanoda_shards.pieces(lo, hi, 4)
                    self.assertGreater(len(cut), 1)
                    self.assertEqual([i for a, b in cut for i in range(a, b)], list(range(lo, hi)))

    def test_broken_worker_stops_the_run(self):
        with patch.object(nanoda_shards, 'replay', side_effect=verify_shards.Refused('bad shard')), \
                self.assertRaisesRegex(RuntimeError, 'the worker for shard 0-5 failed'):
            nanoda_shards.check(self.original, self.tmp, (1, 1), 2, 1)


@unittest.skipUnless(os.environ.get('LEAN_BIN'), 'requires the pinned Nanoda')
class RealChecker(Base):
    """The same small export, now also through the unmodified checker."""

    def nanoda(self, path, assumed):
        row = dict(module='shard', sharded=True, export_bytes=path.stat().st_size)
        return nanoda.check_export(path, row, 1, self.tmp, assumed=assumed)

    def test_good_shards_are_accepted(self):
        out = self.tmp / 'out'
        out.mkdir()
        accepted, failed = nanoda_shards.check(self.original, out, (1, 1), 2, 3)
        self.assertFalse(failed)
        self.assertTrue(nanoda_shards.finish(self.index, accepted, 'T')['ok'])

    def test_false_proof_is_refused(self):
        """The verifier accepts a faithful copy of a wrong proof; Nanoda must not."""
        w = example()
        wrong = json.loads(next(t for t in w if self.is_decl(w, 'thm', 'T.id')(json.loads(t))))['thm']['value']
        bad = self.save('false', edit(w, self.is_decl(w, 'thm', 'T.const'),
                                      lambda r: {'thm': {**r['thm'], 'value': wrong}}))
        out = self.tmp / 'out'
        out.mkdir()
        accepted, failed = nanoda_shards.check(bad, out, (1, 1), 2, 3)
        self.assertEqual(failed, ['T.const'])
        with self.assertRaisesRegex(verify_shards.Refused, "never checked.*'T.const'"):
            nanoda_shards.finish(verify_shards.Index(bad), accepted, 'T')

    def library(self, *names):
        """Declarations of Lean's own library with all they need, from the real exporter."""
        env = {k: v for k, v in os.environ.items() if k != 'LEAN_PATH'}
        env['PATH'] = env['LEAN_BIN'] + os.pathsep + env.get('PATH', '')
        done = subprocess.run([nanoda.tool('leanexport'), 'Init', '--', *names], env=env, cwd=self.tmp,
                              check=True, stdout=subprocess.PIPE, text=True)
        return done.stdout.splitlines()

    def test_pins_are_the_axioms_of_lean(self):
        """The pins are current, and nothing that gives the axioms their meaning is left out."""
        path = self.save('axioms', self.library(*verify_shards.STANDARD))
        read = verify_shards.Reader(path, verify_shards.scan_order(path))
        self.assertEqual({d['text']: d['hash'].hex() for d in read.decls}, verify_shards.PINNED)
        self.assertEqual({d['text'] for d in read.decls if d['kind'] == 'axiom'}, set(verify_shards.STANDARD))

    def test_pins_do_not_depend_on_what_was_exported_before(self):
        """After `Not`, the exporter writes `Iff : (a b : Prop) → Prop` as `(a a : Prop) → Prop`."""
        def binders(lines):
            names, exprs, found = {0: ''}, {}, []
            for rec in map(json.loads, lines):
                if 'in' in rec:
                    names[rec['in']] = (rec.get('str') or {}).get('str')
                elif 'ie' in rec:
                    exprs[rec['ie']] = rec
                elif 'inductive' in rec and names[rec['inductive']['types'][0]['name']] == 'Iff':
                    e = exprs[rec['inductive']['types'][0]['type']]
                    while 'forallE' in e:
                        found.append(names[e['forallE']['name']])
                        e = exprs[e['forallE']['body']]
            return found
        plain, after = self.library(*verify_shards.STANDARD), self.library('Not', *verify_shards.STANDARD)
        self.assertEqual((binders(plain), binders(after)), (['a', 'b'], ['a', 'a']))
        index = verify_shards.Index(self.save('after', after))
        hashes = {d['text']: d['hash'].hex() for d in index.decls}
        self.assertEqual({k: hashes[k] for k in verify_shards.PINNED}, verify_shards.PINNED)

    def test_real_axioms_pass_and_a_false_one_does_not(self):
        lines = self.library('Classical.em')        # uses all three
        real, out = self.save('real', lines), self.tmp / 'out'
        out.mkdir()
        accepted, failed = nanoda_shards.check(real, out, (1, 1), 2, 8)
        self.assertFalse(failed)
        done = nanoda_shards.finish(verify_shards.Index(real), accepted, 'Classical')
        self.assertEqual((done['ok'], done['records']['axiom']), (True, 3))
        # propext : ∀ p : Prop, p. Nanoda knows the axiom by name only; the verifier must refuse it.
        w = Writer()
        w.declare('axiom', 'propext', w.bind('forallE', w.expr('sort', 0), w.expr('bvar', 0)))
        bad = self.save('false', w.lines)
        self.assertTrue(self.nanoda(bad, [])['ok'])
        with self.assertRaisesRegex(verify_shards.Refused, 'propext is not the declaration of that name'):
            verify_shards.Index(bad)

    def test_unlisted_assumption_is_refused(self):
        """A theorem written as an axiom passes only under the verifier's own list."""
        path = self.shard(4, 5)
        self.assertTrue(self.nanoda(path, ['T.id', 'T.use'])['ok'])
        row = self.nanoda(path, ['T.id'])
        self.assertFalse(row['ok'])
        self.assertIn('T.use', row['output'])


if __name__ == '__main__':
    unittest.main()
