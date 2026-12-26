"""Lean text for a certificate and for the theorems that follow from it. Untrusted."""
from . import terms as t
from . import search as S


def op(x):
    return '.' + x


def fop(o):
    a = ' '.join('.' + x if isinstance(x, str) else str(bool(x)).lower() for x in o[1:])
    return '(.%s %s)' % (o[0], a) if a else '.' + o[0]


def head(h):
    k = h[0]
    if k in ('f1', 'f2', 'fdom'):
        return '(.%s %s)' % (k, fop(h[1]))
    return '(.%s %s)' % (k, ' '.join('.' + x for x in h[1:])) if len(h) > 1 else '.' + k


def tm(x):
    if x.h == ('nil',):
        return '.nil'
    if not x.kids:
        return '(.leaf %s %d)' % (head(x.h), x.n)
    return '(.node %s %d %s)' % (head(x.h), x.n, ' '.join(tm(k) for k in x.kids))


def tms(l):
    return '[%s]' % ', '.join(map(tm, l))


def types(l):
    return '[%s]' % ', '.join('.' + x for x in l)


class Code:
    """places in the code of one module"""

    def __init__(self, M, lean):
        self.M, self.lean = M, lean

    def at(self, code):
        """`code` is (instruction list, position)"""
        k, *p = self.M.path[id(code[0])]
        return '(codeAt %s %d [%s])' % (self.lean, k, ', '.join(str(x) for x in (*p, code[1])))

    def ctl(self, c):
        if c[0] == 'blk':
            return '.blk %d %s %s' % (c[1], tms(c[2]), self.at(c[3]))
        return '.lp %d %d %s %s %s' % (c[1], c[2], tms(c[3]), self.at(c[4]), self.at(c[5]))

    def frame(self, f):
        return '⟨%s, %s, [%s], %s, %s⟩' % (self.at(f.code), tms(f.stack), ', '.join(map(self.ctl, f.ctls)), tms(f.locals),
                                          types(f.rts))

    def state(self, s):
        return '⟨%s, [%s], %s, %s, %s⟩' % (self.frame(s.fr), ', '.join(map(self.frame, s.up)), tm(s.mem), tms(s.gs), tm(s.w))


def alone(s):
    """the variables that Lean finds by itself: those that are a slot of the state"""
    return [x.n for x in S.slots(s) if x.h[0] in t.VARS]


def facts(F):
    return '[%s]' % ', '.join('(%s, %s)' % (tm(x), str(v).lower()) for x, v in F)


def script(p, cuts, pairs):
    k = p[0]
    if k in 'ab':
        return '(.%s %d %s)' % (k, p[1], script(p[2], cuts, pairs))
    if k in ('sa', 'sb'):
        return '(.%s %s %s)' % (k, script(p[1], cuts, pairs), script(p[2], cuts, pairs))
    if k in ('fin', 'abs'):
        return '.' + k
    if k == 'eq':
        return '(.eq %s %s %s)' % (tm(p[1]), tm(p[2]), script(p[3], cuts, pairs))
    if k == 'cs':
        return '(.cs %s %s %s)' % (tm(p[1]), script(p[2], cuts, pairs), script(p[3], cuts, pairs))
    if k == 'call':
        return '(.call %d %s)' % (pairs[p[1]], script(p[2], cuts, pairs))
    c = cuts[p[1]]
    known = set(alone(c.a) + alone(c.b))
    th = ['(%d, %s)' % (v, tm(x)) for v, x in sorted(p[2].items()) if v not in known]
    return '(.cut %d [%s])' % (c.index, ', '.join(th))


def value(x):
    w = x.h[1]
    return '.i32 %d#32' % x.n if w == 'w32' else '.i64 %d#64' % x.n


def symbol(label):
    return '[%s]' % ', '.join(map(str, label.encode()))


def theorem(P, order, cuts, A, B, name, label):
    """Lean text for one pair; `A` and `B` are the namespaces of the two decoded modules"""
    f, g = P.root
    init = P.mode == 'init'
    pairs = [p for p in order if not (init and p == P.root)]
    ix = {p: i for i, p in enumerate(pairs)}
    cutd = P.cuts
    ca, cb = Code(P.A, A + '.module'), Code(P.B, B + '.module')

    def pair(p):
        return '(%d, %d, %s)' % (p[0], p[1], script(P.pairs[p], cutd, ix))
    ps, rs = P.A.ftype(f)
    out = ['namespace ' + name, 'def cert : Cert where', '  A := %s.module' % A, '  B := %s.module' % B,
           '  priv := %s' % str(P.priv).lower(), '  ga := ' + tms(P.ga), '  gb := ' + tms(P.gb), '  min := %d' % P.min,
           '  pairs := [%s]' % ',\n    '.join(map(pair, pairs)),
           '  cuts := [%s]' % ',\n    '.join('(⟨%s,\n     %s,\n     %s⟩,\n     %s)' % (ca.state(c.a), cb.state(c.b), facts(c.facts),
                                                                               script(c.script, cutd, ix)) for c in cuts),
           'theorem ok : cert.ok = true := krfl%']
    e = symbol(label)
    dec = ('decode {a}.bytes = some {a}.module ∧ decode {b}.bytes = some {b}.module ∧\n'
           '    {a}.module.exports.filter (fun e => e.name == {e}) = [⟨{e}, 0, {f}⟩] ∧\n'
           '    {b}.module.exports.filter (fun e => e.name == {e}) = [⟨{e}, 0, {g}⟩]').format(a=A, b=B, e=e, f=f, g=g)
    dpf = '%s.decode_eq, %s.decode_eq, krfl%%, krfl%%' % (A, B)
    out.append('theorem decoded : %s :=\n  ⟨%s⟩' % (dec, dpf))
    priv = ' (own : host.indirect = none)' if P.priv else ''
    hp = '(fun _ => own)' if P.priv else '(fun h => absurd h (by decide))'
    ty = '⟨%s, %s⟩' % (types(ps), types(rs))

    def runs(a, b):
        return ('(left : invoke host lo %s.module %d args %s ≠ .oof) (right : invoke host hi %s.module %d args %s ≠ .oof)'
                % (A, f, a, B, g, b), 'invoke host lo %s.module %d args %s' % (A, f, a), 'invoke host hi %s.module %d args %s' % (B, g, b))
    if P.mode == 'any':
        h, l, r = runs('st', 'st')
        out.append('''theorem agree {σ : Type} (host : Host σ) (lo hi : Nat) (args : List Value) (st : Store σ)%s
    (typed : args.map tyOf = %s) (globals : st.globals.map tyOf = %s)
    %s :
    %s =
      %s :=
  RRel.eq (C := cert) rfl (Cert.finished cert host ok %s (k := 0) rfl (ft := %s) krfl%% args typed st st
    (SRel.same (gts := %s) rfl rfl st globals) (Nat.zero_le _) lo hi left right)''' %
                   (priv, types(ps), types(P.A.gts), h, l, r, hp, ty, types(P.A.gts)))
    else:
        ia, ib = (tuple(S.constant(T, i) for T, _, i in M.m.globals) for M in (P.A, P.B))
        if None not in ia + ib:
            sa, sb = ('⟨mem, [%s], w⟩' % ', '.join(map(value, x)) for x in (ia, ib))
            h, l, r = runs(sa, sb)
            stm = '''theorem agree {σ : Type} (host : Host σ) (lo hi : Nat) (args : List Value) (mem : Mem) (w : World σ)%s
    (typed : args.map tyOf = %s) (size : %d ≤ mem.size)
    %s :
    RRel cert (itp cert host) (%s)
      (%s) :=
''' % (priv, types(ps), P.min, h, l, r)
            rho = {}
            for tmpl, c in ((P.ga, ia), (P.gb, ib)):
                for v, x in zip(tmpl, c):
                    if v.h[0] == 'var':
                        rho[v.n] = x
            if any(rho[v.n] is not x for v, x in zip(P.gb, ib) if v.h[0] == 'var') or \
                    any(rho[v.n] is not x for v, x in zip(P.ga, ia) if v.h[0] == 'var'):
                stm = None
        else:
            stm = None
        if init:
            out.append('def root : Nat × Nat × Prf := %s' % pair(P.root))
            out.append('theorem root_ok : cert.okRoot %s %s root = true := krfl%%' % (tms(P.ea), tms(P.eb)))
            out.append(stm + '  Cert.finished_at cert host ok %s root_ok (ft := %s) krfl%% args typed '
                       '%s %s rfl rfl (fun _ => .l []) rfl rfl size lo hi left right' % (hp, ty, sa, sb))
        else:
            h, l, r = runs('st', "st'")
            out.append('''theorem related {σ : Type} (host : Host σ) (lo hi : Nat) (args : List Value) (st st' : Store σ)%s
    (typed : args.map tyOf = %s) (same : SRel cert (itp cert host) st st') (size : %d ≤ st.mem.size)
    %s :
    RRel cert (itp cert host) (%s)
      (%s) :=
  Cert.finished cert host ok %s (k := 0) rfl (ft := %s) krfl%% args typed st st' same size lo hi left right''' %
                       (priv, types(ps), P.min, h, l, r, hp, ty))
            if stm:
                f_ = 'fun i => match i with %s | _ => .l []' % ' '.join('| %d => .v (%s)' % (v, value(x)) for v, x in sorted(rho.items()))
                out.append(stm + "  related host lo hi args _ _%s typed ⟨rfl, rfl, %s, rfl, rfl⟩ size left right" % (' own' if P.priv else '', f_))
            else:
                return None
    out.append('#print axioms agree\n#print axioms decoded\nend ' + name)
    return '\n'.join(out)
